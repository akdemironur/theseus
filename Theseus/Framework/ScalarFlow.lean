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
  /-- Empty only for a two-parameter query. Source identifiers are nonempty. -/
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
    | .binary i "-=" (.var h id) rhs => do
      shape i .int .lvalue
      shape h .int .lvalue
      pure (id, Val.op "-" (.var id) (← scalar c s none rhs))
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

/-- Propose the value of a constant threshold or initializer, including the common
    spelling (-2147483647 - 1). The read proof checks the original
    operations and the signed range of every intermediate result. -/
private def constant? (e : Expr) : OptionT (Except String) Int := do
  guard (e.info.ty == .int && e.info.cat == .prvalue)
  let n ← match e with
    | .lit _ n => pure n
    | .unary _ "-" false a => pure (-(← constant? a))
    | .binary _ "-" a b => pure ((← constant? a) - (← constant? b))
    | .binary _ "+" a b => pure ((← constant? a) + (← constant? b))
    | _ => failure
  unless -2147483648 ≤ n && n ≤ 2147483647 do
    throwThe String "comparison constant overflows signed int, check every intermediate operation"
  return n

private def threshold (e : Expr) : Except String Expr := do
  match ← (constant? e).run with
  | some n => return .lit e.info n
  | none => return e

/-- A body test may combine read-only comparisons. Keep the tree intact
    so that each short-circuit branch is executed in the source order. -/
private def condition (c : Context) (s : Store) : Expr → Except String Val
  | .unary i "!" false inner => do
    shape i .bool .prvalue
    -- The right slot is unused for logical negation.
    return .op "!" (← condition c s inner) (.lit 0)
  | .binary i op left right => do
    if op == "&&" || op == "||" then
      shape i .bool .prvalue
      return .op op (← condition c s left) (← condition c s right)
    test c s none (.binary i op (← threshold left) (← threshold right))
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
    let value := subst store (← scalar c store none (← threshold init))
    if let .op .. := value then
      -- A read of the first element still requires a proof of nonemptiness.
      unless value == .op "[]" (.var c.ptr) (.lit 0) do
        throw "expected a literal, a scalar copy or the first element as initializer"
    store := store ++ [(d.id,value)]
  return store

/-- A guard continues on a miss. A leading break or return stops
    on a hit. In all cases the read requires a separate bounds proof. -/
inductive Scan where
  | continues (test : Val)
  | breaks (test : Val)
  | returns (test : Val) (signedFallback : Bool)
  | crossing (test : Val) (total : String)
  | windowFirst (fill : Val) (test : Val) (total : String)
  deriving Inhabited

def inferWithCondition (f : Theseus.Func) : Except String (Plan × Option Scan × Bool) := do
  let params := f.params.map Param.id
  unless f.result == .int && (params.length == 2 || params.length == 3) && params.eraseDups == params &&
      f.params.all (fun d => !d.id.isEmpty && !d.isRef) do
    throw "expected an integer function with two or three distinct by-value parameters"
  let [pointer] := f.params.filter (·.ty == .ptr .int) | throw "expected one integer pointer"
  let ints := (f.params.filter (·.ty == .int)).map Param.id
  unless ints.length + 1 == params.length do throw "expected integer scalar parameters"
  let c : Context := ⟨pointer.id, ints⟩
  let .block body := f.body | throw "expected a function block"
  let some (.ret (some ret)) := body.getLast? | throw "expected a final return"
  let before ← sequence 128 body.dropLast
  let (setup, guard, body, incr, isFor) ← match before.getLast? with
    | some (.loop guard body .skip true) => pure ([], guard, body, Stmt.skip, false)
    | some (.block [pre, .loop guard body incr true]) => do
      pure (← sequence 128 [pre], guard, body, incr, true)
    | _ => throw "expected one while or for loop"
  let outer ← initializeLocals c before.dropLast
  let locals ← initializeLocals c setup outer
  let values := locals.map fun (id,_) => (id, Val.var id)
  -- Analyze only the work after a miss. The proof still executes the
  -- original branch and unwinds both blocks on a hit.
  let (bound, scan, work) ← match guard, body with
    | .binary i "&&" left right, _ => do
      shape i .bool .prvalue
      pure (left, some (Scan.continues (← condition c locals right)), body)
    | _, .block (.branch hit (.block [.brk]) .skip :: rest) => do
      pure (guard, some (Scan.breaks (← condition c locals hit)), Stmt.block rest)
    | _, .block (.branch hit (.block [.ret (some value)]) .skip :: rest) => do
      discard (scalar c locals none value)
      let fallback ← scalar c outer none (← threshold ret)
      pure (guard, some (Scan.returns (← condition c locals hit) (fallback == .lit (-1))), Stmt.block rest)
    | _, .block (phase@(.branch fill _ _) :: .branch hit (.block [.ret (some value)]) .skip :: rest) => do
      discard (scalar c locals none value)
      unless (← scalar c outer none (← threshold ret)) == .lit (-1) do
        throw "a first-window search requires a -1 fallback"
      let .op _ (.var cursor) _ ← test c locals none guard
        | throw "expected the cursor on the left of the loop guard"
      let [total] := (locals.map Prod.fst).erase cursor
        | throw "expected one cursor and one rolling sum"
      let scan := Scan.windowFirst (← condition c locals fill) (← condition c locals hit) total
      pure (guard, some scan, Stmt.block (phase :: rest))
    | _, .block (.eval add :: .branch hit (.block [.ret (some value)]) .skip :: rest) => do
      discard (scalar c locals none value)
      unless (← scalar c outer none (← threshold ret)) == .lit (-1) do
        throw "a prefix crossing requires a -1 fallback"
      let state ← update c values add
      let some (total, rhs) := state.find? (fun (id,v) => v != .var id)
        | throw "expected a running sum before the return test"
      let [cursor] := (locals.map Prod.fst).erase total
        | throw "expected a cursor and a sum before the return test"
      let input := Val.op "[]" (.var c.ptr) (.var cursor)
      unless rhs == .op "+" (.var total) input do
        throw "expected to add the current element before the return test"
      pure (guard, some (Scan.crossing (← condition c locals hit) total), Stmt.block rest)
    | _, _ => pure (guard, none, body)
  let iteration := if isFor then Stmt.seq [work, incr] else work
  let (lo, hi) ← match ← test c locals none bound with
    | .op "<" (.var a) (.var b) => pure (a,b)
    | .op ">" (.var a) (.var b) => pure (b,a)
    | _ => throw "expected a strict comparison of two variables"
  let .var len := subst locals (.var hi) | throw "upper bound must come from an argument"
  unless ints.contains len do throw "unknown length argument"
  let arg := (ints.erase len).headD ""
  let result ← match scan with
    | some (.crossing _ total) | some (.windowFirst _ _ total) => do
      unless hi == len && !arg.isEmpty && locals.length == 2 && total != lo &&
          locals.lookup lo == some (.lit 0) && locals.lookup total == some (.lit 0) do
        throw "expected a zero-based running sum before the return test"
      pure lo
    | some (.returns ..) => do
      -- Track the stopping index. Both actual return expressions stay
      -- in the selected body and must independently prove their answers.
      unless (locals == [(lo, .lit 0)] || locals == [(lo, .lit 1)]) && hi == len do
        throw "early return requires one cursor starting at zero or one and a length bound"
      pure lo
    | _ => do
      let .var id ← scalar c outer none ret | throw "expected a return variable"
      pure id
  let write := fun (p : Path) e => do return {p with values := ← update c p.values e}
  let paths ← step write (fork c) 128 iteration ⟨[],values,[]⟩
  return (⟨c.ptr, len, arg, params, locals, lo, hi, result, paths, params.length + locals.length⟩, scan, isFor)

def inferWithControl (f : Theseus.Func) : Except String (Plan × Bool × Bool) := do
  let (plan, scan, isFor) ← inferWithCondition f
  return (plan, scan.isSome, isFor)

def inferWithGuard (f : Theseus.Func) : Except String (Plan × Bool) := do
  let (plan, scan, _) ← inferWithControl f
  return (plan, scan)

def infer (f : Theseus.Func) : Except String Plan := Prod.fst <$> inferWithGuard f

end Theseus.Framework.Buffer.Scalar.Flow
