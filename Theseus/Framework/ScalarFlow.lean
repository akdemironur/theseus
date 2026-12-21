import Theseus.Framework.ScalarCall

/-! Structural proposals for a scalar loop over a read-only integer view.
    The analysis visits both arms even for a constant comparison. A plan
    needs separate proofs of feasibility, progress, access and arithmetic. -/

namespace Theseus.Framework.Buffer.Scalar.Flow

inductive Val where
  | var (id : String)
  | lit (n : Int)
  | op (kind : String) (l r : Val)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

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

private abbrev Store := List (String × Val)

private def subst (s : Store) : Val → Val
  | .var id => (s.lookup id).getD (.var id)
  | .lit n => .lit n
  | .op op a b => .op op (subst s a) (subst s b)

private structure Context where
  ptr : String
  ints : List String

private def shape (i : Info) (ty : Ty) (cat : Cat) : Except String Unit := do
  unless i.ty == ty && i.cat == cat do throw s!"unexpected expression type or category at {i.atLoc}"

private def scalar (c : Context) (s : Store) : Expr → Except String Val
  | .lit i n => do
    shape i .int .prvalue
    return .lit n
  | .cast i "LValueToRValue" (.var h id) => do
    shape i .int .prvalue
    shape h .int .lvalue
    unless c.ints.contains id || (s.lookup id).isSome do throw s!"unknown integer {id}"
    return .var id
  | .cast i "LValueToRValue" (.binary j "[]" ptr index) => do
    shape i .int .prvalue
    shape j .int .lvalue
    let .cast k "LValueToRValue" (.var h id) := ptr | throw "expected a pointer read"
    shape k (.ptr .int) .prvalue
    shape h (.ptr .int) .lvalue
    unless id == c.ptr do throw s!"unknown pointer {id}"
    return .op "[]" (.var id) (← scalar c s index)
  | .binary i op lhs rhs => do
    shape i .int .prvalue
    unless ["+", "-", "*", "/", "%"].contains op do throw s!"unsupported arithmetic {op}"
    return .op op (← scalar c s lhs) (← scalar c s rhs)
  | e => throw s!"unsupported integer expression at {e.info.atLoc}"

private def test (c : Context) (s : Store) (e : Expr) : Except String Val := do
  let .binary i op lhs rhs := e | throw "expected comparison"
  shape i .bool .prvalue
  unless ["<", ">", "<=", ">=", "==", "!="].contains op do throw s!"unsupported comparison {op}"
  return .op op (← scalar c s lhs) (← scalar c s rhs)

private def update (c : Context) (s : Store) (e : Expr) : Except String Store := do
  let (id, rhs) ← match e with
    | .binary i "=" (.var h id) rhs => do
      shape i .int .lvalue
      shape h .int .lvalue
      pure (id, ← scalar c s rhs)
    | .unary i "++" false (.var h id) => do
      shape i .int .lvalue
      shape h .int .lvalue
      pure (id, Val.op "+" (.var id) (.lit 1))
    | _ => throw s!"unsupported local update at {e.info.atLoc}"
  unless (s.lookup id).isSome do throw s!"write outside loop locals {id}"
  let value := subst s rhs
  return s.map fun (key,v) => (key, if key == id then value else v)

/-- Keep the observation finite even for a long sequence of independent tests. -/
private def appendPaths (a b : List Path) : Except String (List Path) := do
  unless a.length + b.length ≤ 256 do throw "more than 256 iteration paths"
  return a ++ b

/- Syntactic fuel makes the analysis reducible during elaboration.
    Exhaustion is a diagnostic. Runtime iteration counts are unrestricted. -/
mutual
  private def step (fuel : Nat) (c : Context) (stmt : Stmt) (p : Path) : Except String (List Path) := do
    let n+1 := fuel | throw "iteration syntax budget exceeded"
    match stmt with
    | .skip => return [p]
    | .eval e => return [{ p with values := ← update c p.values e }]
    | .block ss | .seq ss => steps n c ss [p]
    | .branch e yes no =>
      let cond ← test c p.values e
      let actual := subst p.values cond
      let choose b := { p with tests := p.tests ++ [(cond,b)], resolved := p.resolved ++ [(actual,b)] }
      appendPaths (← step n c yes (choose true)) (← step n c no (choose false))
    | _ => throw "expected local updates or branches within the loop"

  private def steps (fuel : Nat) (c : Context) (ss : List Stmt) (paths : List Path) : Except String (List Path) := do
    let n+1 := fuel | throw "statement list budget exceeded"
    match ss with
    | [] => return paths
    | s :: rest =>
      let mut next := []
      for p in paths do
        next ← appendPaths next (← step n c s p)
      steps n c rest next
end

private def sequence : Nat → List Stmt → Except String (List Stmt)
  | 0, _ => throw "function syntax budget exceeded"
  | _+1, [] => pure []
  | n+1, .skip :: tail => sequence n tail
  | n+1, .seq items :: tail => return (← sequence n items) ++ (← sequence n tail)
  | n+1, s :: tail => return s :: (← sequence n tail)

private def initializeLocals (c : Context) (ss : List Stmt) : Except String Store := do
  let mut store : Store := []
  for stmt in ss do
    let .decl d init := stmt | throw "expected initialized locals before the loop"
    unless d.ty == .int && !d.isRef do throw "expected a local integer"
    if d.id.isEmpty || d.id == c.ptr || c.ints.contains d.id || (store.lookup d.id).isSome then
      throw s!"invalid local identifier {d.id}"
    let value := subst store (← scalar c store init)
    if let .op .. := value then throw "expected a literal or a scalar copy as initializer"
    store := store ++ [(d.id,value)]
  return store

/-- Infer roles from the signature and the initial upper bound. The guard
    may compare the bounds in either order. Integer formals remain fixed. -/
def infer (f : Theseus.Func) : Except String Plan := do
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
  let some (.loop guard body .skip true) := before.getLast? | throw "expected one while loop"
  let locals ← initializeLocals c before.dropLast
  let .var result ← scalar c locals ret | throw "expected a return variable"
  let (lo, hi) ← match ← test c locals guard with
    | .op "<" (.var a) (.var b) => pure (a,b)
    | .op ">" (.var a) (.var b) => pure (b,a)
    | _ => throw "expected a strict comparison of two variables"
  let .var len := subst locals (.var hi) | throw "upper bound must come from an argument"
  let [arg] := ints.erase len | throw "unknown length argument"
  let values := locals.map fun (id,_) => (id, Val.var id)
  let paths ← step 128 c body ⟨[],values,[]⟩
  return ⟨c.ptr, len, arg, params, locals, lo, hi, result, paths, params.length + locals.length⟩

end Theseus.Framework.Buffer.Scalar.Flow
