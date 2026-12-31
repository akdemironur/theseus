import Theseus.Framework.LoopSyntax

/-! Structural proposals for a scalar loop over a read-only integer view.
    The analysis visits both arms even for a constant comparison. A plan
    needs separate proofs of feasibility, progress, access and arithmetic. -/

namespace Theseus.Framework.Buffer.Scalar.Flow

open LoopSyntax

abbrev Val := LoopSyntax.Val
namespace Val
export LoopSyntax.Val (var lit op)
end Val

/-- Tests keep the source operand names. Resolved tests use each operand
    at the point of the comparison, before executing the selected arm.
    Values are the final locals in declaration order. All substitutions
    refer to the state on entry to this iteration. -/
structure Path where
  tests : List (Val × Bool)
  values : List (String × Val)
  resolved : List (Val × Bool)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Parameters and locals both follow source order. Slots include every
    parameter and each pre-loop declaration, irrespective of branch. -/
structure Plan where
  ptr : String
  len : String
  arg : String
  params : List String
  locals : List (String × Val)
  lo : String
  hi : String
  result : String
  paths : List Path
  slots : Nat
  deriving Repr, BEq, Inhabited, Lean.ToExpr

private def subst (s : Store) : Val → Val
  | .var id => (s.lookup id).getD (.var id)
  | .lit n => .lit n
  | .read n i => .read n (subst s i)
  | .op op a b => .op op (subst s a) (subst s b)

private def update (c : Context) (s : Store) (e : Expr) : Except String Store := do
  let (id, rhs) ← match e with
    | .binary i "=" (.var h id) rhs => do
      shape i .int .lvalue
      shape h .int .lvalue
      pure (id, ← scalar c s none rhs)
    | .binary i "+=" (.var h id) rhs => do
      shape i .int .lvalue
      shape h .int .lvalue
      pure (id, Val.op "+" (.var id) (← scalar c s none rhs))
    | .binary i "*=" (.var h id) rhs => do
      shape i .int .lvalue
      shape h .int .lvalue
      pure (id, Val.op "*" (.var id) (← scalar c s none rhs))
    | .unary i "++" post (.var h id) => do
      shape i .int (if post then .prvalue else .lvalue)
      shape h .int .lvalue
      pure (id, Val.op "+" (.var id) (.lit 1))
    | _ => throw s!"unsupported local update at {e.info.atLoc}"
  unless (s.lookup id).isSome do throw s!"write outside loop locals {id}"
  let value := subst s rhs
  return s.map fun (key,v) => (key, if key == id then value else v)

/-- A body test may combine read-only comparisons. Keep the tree intact
    so that each short-circuit branch is executed in the source order. -/
private def condition (c : Context) (s : Store) : Expr → Except String Val
  | .unary i "!" false inner => do
    shape i .bool .prvalue
    -- The right slot is unused for logical negation.
    return .op "!" (← condition c s inner) (.lit 0)
  | e@(.binary i op left right) => do
    if op == "&&" || op == "||" then
      shape i .bool .prvalue
      return .op op (← condition c s left) (← condition c s right)
    test c s none e
  | e => test c s none e

private def fork (c : Context) (p : Path) (e : Expr) : Except String (Bool → Path) := do
  let cond ← condition c p.values e
  let actual := subst p.values cond
  return fun b => { p with tests := p.tests ++ [(cond,b)], resolved := p.resolved ++ [(actual,b)] }

private def initializeLocals (c : Context) (ss : List Stmt) (outer : Store := []) : Except String Store := do
  let mut store := outer
  for stmt in ss do
    let .decl d init := stmt | throw "expected initialized locals before the loop"
    unless d.ty == .int && !d.isRef do throw "expected a local integer"
    if d.id.isEmpty || d.id == c.ptr || c.ints.contains d.id || (store.lookup d.id).isSome then
      throw s!"invalid local identifier {d.id}"
    let value := subst store (← scalar c store none init)
    if let .op .. := value then throw "expected a literal or a scalar copy as initializer"
    store := store ++ [(d.id,value)]
  return store

/-- Preserve the right side of the loop guard for a separate proof
    that it continues exactly on misses, under an in-bounds hypothesis. -/
def inferWithCondition (f : Theseus.Func) : Except String (Plan × Option Val × Bool) := do
  let params := f.params.map Param.id
  unless f.result == .int && params.length == 3 && params.eraseDups == params &&
      f.params.all (fun d => !d.id.isEmpty && !d.isRef) do
    throw "expected an integer function with three distinct by-value parameters"
  let [pointer] := f.params.filter (·.ty == .ptr .int) | throw "expected one integer pointer"
  let ints := (f.params.filter (·.ty == .int)).map Param.id
  unless ints.length == 2 do throw "expected two integers"
  let c : Context := ⟨pointer.id, ints⟩
  let .block body := f.body | throw "expected a function block"
  let some (.ret (some ret)) := body.getLast? | throw "expected a final return"
  let before ← sequence 128 body.dropLast
  let (setup, guard, iteration, isFor) ← match before.getLast? with
    | some (.loop guard body .skip true) => pure ([], guard, body, false)
    | some (.block [pre, .loop guard body incr true]) => do
      -- Only the proposal visits these as a sequence. The proof executes
      -- the original block, body and increment in their actual scopes.
      pure (← sequence 128 [pre], guard, Stmt.seq [body, incr], true)
    | _ => throw "expected one while or for loop"
  let outer ← initializeLocals c before.dropLast
  let .var result ← scalar c outer none ret | throw "expected a return variable"
  let locals ← initializeLocals c setup outer
  let (bound, scan) ← match guard with
    | .binary i "&&" left right => do
      shape i .bool .prvalue
      pure (left, some (← condition c locals right))
    | _ => pure (guard, none)
  let (lo, hi) ← match ← test c locals none bound with
    | .op "<" (.var a) (.var b) => pure (a,b)
    | .op ">" (.var a) (.var b) => pure (b,a)
    | _ => throw "expected a strict comparison of two variables"
  let .var len := subst locals (.var hi) | throw "upper bound must come from an argument"
  let [arg] := ints.erase len | throw "unknown length argument"
  let values := locals.map fun (id,_) => (id, Val.var id)
  let write := fun (p : Path) e => do return {p with values := ← update c p.values e}
  let paths ← step write (fork c) 128 iteration ⟨[],values,[]⟩
  return (⟨c.ptr, len, arg, params, locals, lo, hi, result, paths, params.length + locals.length⟩, scan, isFor)

def inferWithControl (f : Theseus.Func) : Except String (Plan × Bool × Bool) := do
  let (plan, miss, isFor) ← inferWithCondition f
  return (plan, miss.isSome, isFor)

def inferWithGuard (f : Theseus.Func) : Except String (Plan × Bool) := do
  let (plan, scan, _) ← inferWithControl f
  return (plan, scan)

def infer (f : Theseus.Func) : Except String Plan := Prod.fst <$> inferWithGuard f

end Theseus.Framework.Buffer.Scalar.Flow
