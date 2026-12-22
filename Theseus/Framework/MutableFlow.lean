import Theseus.Framework.ScalarCall

/-! Symbolic proposals for an integer loop over one mutable array.
    No branch is pruned and no read is simplified using assumptions about
    aliasing. Bounds, signed arithmetic, progress and the behavior of the
    selected body still require proofs from the execution rules. -/
namespace Theseus.Framework.Buffer.Mutable.Flow

inductive Val where
  | var (id : String)
  | lit (n : Int)
  | op (kind : String) (l r : Val)
  | read (version : Nat) (index : Val)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Writes are chronological (index, value) pairs. A read at version j sees
    exactly the first j writes. Substitution at the instant of evaluation
    freezes both the index and the version, including for saved temporaries.
    Tests are resolved in source order. Local values follow declaration order. -/
structure Path where
  tests : List (Val × Bool)
  values : List (String × Val)
  writes : List (Val × Val)
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Initializers use the function arguments and initial array. The guard,
    iteration paths and return expression use the current loop head as
    their origin, with version zero denoting that head's array. -/
structure Plan where
  params : List String
  ptr : String
  len : String
  arg : Option String
  locals : List (String × Val)
  guard : Val
  paths : List Path
  slots : Nat
  ret : Option Val
  deriving Repr, BEq, Inhabited, Lean.ToExpr

private structure Context where
  ptr : String
  ints : List String

private def shape (i : Info) (ty : Ty) (cat : Cat) : Except String Unit := do
  unless i.ty == ty && i.cat == cat do throw s!"unexpected type or category at {i.atLoc}"

private def base (c : Context) (i : Info) (ptr : Expr) : Except String Unit := do
  shape i .int .lvalue
  let .cast k "LValueToRValue" (.var h id) := ptr | throw "expected a pointer read"
  shape k (.ptr .int) .prvalue
  shape h (.ptr .int) .lvalue
  unless id == c.ptr do throw s!"unknown pointer {id}"

/-- This fragment has side-effect-free operands. A lookup returns a resolved
    value directly, without substituting into it a second time. -/
private def scalar (c : Context) (p : Path) : Expr → Except String Val
  | .lit i n => do
    shape i .int .prvalue
    return .lit n
  | .cast i "LValueToRValue" (.var h id) => do
    shape i .int .prvalue
    shape h .int .lvalue
    if let some v := p.values.lookup id then return v
    unless c.ints.contains id do throw s!"unknown integer {id}"
    return .var id
  | .cast i "LValueToRValue" (.binary j "[]" ptr index) => do
    shape i .int .prvalue
    base c j ptr
    return .read p.writes.length (← scalar c p index)
  | .binary i op l r => do
    shape i .int .prvalue
    unless ["+", "-", "*", "/", "%"].contains op do throw s!"unsupported arithmetic {op}"
    return .op op (← scalar c p l) (← scalar c p r)
  | e => throw s!"unsupported integer expression at {e.info.atLoc}"

private def test (c : Context) (p : Path) (e : Expr) : Except String Val := do
  let .binary i op l r := e | throw "expected comparison"
  shape i .bool .prvalue
  unless ["<", ">", "<=", ">=", "==", "!="].contains op do
    throw s!"unsupported comparison {op}"
  return .op op (← scalar c p l) (← scalar c p r)

private def update (c : Context) (p : Path) (e : Expr) : Except String Path := do
  if let .binary i "=" (.binary j "[]" ptr index) rhs := e then
    shape i .int .lvalue
    base c j ptr
    let value ← scalar c p rhs
    let atIndex ← scalar c p index
    return {p with writes := p.writes ++ [(atIndex,value)]}
  let (id, v) ← match e with
    | .binary i "=" (.var h id) rhs => do
      shape i .int .lvalue
      shape h .int .lvalue
      pure (id, ← scalar c p rhs)
    | .unary i op false (.var h id) => do
      shape i .int .lvalue
      shape h .int .lvalue
      unless op == "++" || op == "--" do throw s!"unsupported update {op}"
      let some old := p.values.lookup id | throw s!"unknown local {id}"
      pure (id, Val.op (if op == "++" then "+" else "-") old (.lit 1))
    | _ => throw s!"unsupported update at {e.info.atLoc}"
  unless (p.values.lookup id).isSome do throw s!"write outside loop locals {id}"
  return {p with values := p.values.map fun (k,x) => (k, if k == id then v else x)}

private def appendPaths (a b : List Path) : Except String (List Path) := do
  unless a.length + b.length ≤ 256 do throw "more than 256 iteration paths"
  return a ++ b

/- Fuel limits syntax traversal, independently of the runtime iteration count. -/
mutual
  private def step (fuel : Nat) (c : Context) (stmt : Stmt) (p : Path) : Except String (List Path) := do
    let n+1 := fuel | throw "iteration syntax budget exceeded"
    match stmt with
    | .skip => return [p]
    | .eval e => return [← update c p e]
    | .block ss | .seq ss => steps n c ss [p]
    | .branch e yes no =>
      let v ← test c p e
      let choose b := {p with tests := p.tests ++ [(v,b)]}
      appendPaths (← step n c yes (choose true)) (← step n c no (choose false))
    | _ => throw "expected updates or branches within the loop"

  private def steps (fuel : Nat) (c : Context) (ss : List Stmt) (paths : List Path) :
      Except String (List Path) := do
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

/-- The index is relative to the integer formals alone. Only the
    read-only scalar entry point enables additional integer arguments. -/
private def inferCore (f : Theseus.Func) (lengthIndex : Nat) (many : Bool) : Except String Plan := do
  let params := f.params.map Param.id
  unless params.eraseDups == params && f.params.all (fun d =>
      !d.id.isEmpty && d.id != "this" && !d.isRef) do throw "expected distinct by-value parameters"
  let [ptr] := f.params.filter (·.ty == .ptr .int) | throw "expected one integer pointer"
  let ints := (f.params.filter (·.ty == .int)).map Param.id
  unless !ints.isEmpty && (many || ints.length ≤ 2) && params.length == ints.length + 1 do
    if many then throw "expected by-value integers alongside the pointer"
    throw "expected one or two integer arguments alongside the pointer"
  let some len := ints[lengthIndex]? | throw "length index outside integer parameters"
  let c : Context := ⟨ptr.id, ints⟩
  let .block body := f.body | throw "expected a function block"
  let items ← sequence 128 body
  let (before, ret) ← match f.result, items.getLast? with
    | .void, _ => pure (items, none)
    | .int, some (.ret (some e)) => pure (items.dropLast, some e)
    | _, _ => throw "expected void fallthrough or a final integer return"
  let some (.loop guard body .skip true) := before.getLast? | throw "expected one while loop"
  let mut locals := []
  for stmt in before.dropLast do
    let .decl d init := stmt | throw "expected initialized locals before the loop"
    unless d.ty == .int && !d.isRef do throw "expected a local integer"
    if d.id.isEmpty || d.id == "this" || params.contains d.id || (locals.lookup d.id).isSome then
      throw s!"invalid local identifier {d.id}"
    let v ← scalar c ⟨[],locals,[]⟩ init
    locals := locals ++ [(d.id,v)]
  let head : Path := ⟨[],locals.map (fun (id,_) => (id, Val.var id)),[]⟩
  let cond ← test c head guard
  let paths ← step 128 c body head
  let result ← ret.mapM (scalar c head)
  return ⟨params, ptr.id, len, (ints.erase len).head?, locals, cond, paths,
    params.length + locals.length, result⟩

/-- Original mutable fragment with one or two integer arguments. -/
def infer (f : Theseus.Func) (lengthIndex : Nat := 0) : Except String Plan :=
  inferCore f lengthIndex false

/-- Immutable non-length integers, in parameter order. `arg` is their head. -/
def Plan.scalarIds (p : Plan) := (p.params.erase p.ptr).erase p.len

private def uses (id : String) : Val → Bool
  | .var v => id == v
  | .read _ i => uses id i
  | .op _ l r => uses id l || uses id r
  | .lit _ => false

/-- Resolve the length using the guard and the substituted initializers
    of any local operands. Never choose between ambiguous candidates. -/
private def identify (plan : Plan) : Except String Plan := do
  if plan.arg.isNone then return plan
  let mentions := fun id => uses id plan.guard ||
    plan.locals.any fun (name,init) => uses name plan.guard && uses id init
  let ints := plan.params.erase plan.ptr
  let [len] := ints.filter mentions
    | throw "expected a unique length argument in the loop comparison"
  return {plan with len, arg := (ints.erase len).head?}

def discover (f : Theseus.Func) : Except String Plan := do
  identify (← infer f)

/-- Physical plan only. No argument becomes a writable local. -/
def discoverScalars (f : Theseus.Func) : Except String Plan := do
  let plan ← identify (← inferCore f 0 true)
  unless plan.ret.isSome do throw "expected an integer return"
  unless plan.paths.all (·.writes.isEmpty) do throw "array write in read-only body"
  return plan

end Theseus.Framework.Buffer.Mutable.Flow
