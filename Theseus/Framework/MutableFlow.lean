import Theseus.Framework.LoopSyntax

/-! Symbolic proposals for an integer loop over one mutable array.
    No branch is pruned and no read is simplified using assumptions about
    aliasing. Bounds, signed arithmetic, progress and the behavior of the
    selected body still require proofs from the execution rules. -/
namespace Theseus.Framework.Buffer.Mutable.Flow

open LoopSyntax

abbrev Val := LoopSyntax.Val
namespace Val
export LoopSyntax.Val (var lit op read)
end Val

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

private def value (c : Context) (p : Path) := scalar c p.values (some p.writes.length)

private def fork (c : Context) (p : Path) (e : Expr) : Except String (Bool → Path) := do
  let v ← test c p.values (some p.writes.length) e
  return fun b => {p with tests := p.tests ++ [(v,b)]}

private def update (c : Context) (p : Path) (e : Expr) : Except String Path := do
  if let .binary i "=" (.binary j "[]" ptr index) rhs := e then
    shape i .int .lvalue
    base c j ptr
    let val ← value c p rhs
    let atIndex ← value c p index
    return {p with writes := p.writes ++ [(atIndex,val)]}
  let (id, v) ← match e with
    | .binary i "=" (.var h id) rhs => do
      shape i .int .lvalue
      shape h .int .lvalue
      pure (id, ← value c p rhs)
    | .unary i op false (.var h id) => do
      shape i .int .lvalue
      shape h .int .lvalue
      unless op == "++" || op == "--" do throw s!"unsupported update {op}"
      let some old := p.values.lookup id | throw s!"unknown local {id}"
      pure (id, Val.op (if op == "++" then "+" else "-") old (.lit 1))
    | _ => throw s!"unsupported update at {e.info.atLoc}"
  unless (p.values.lookup id).isSome do throw s!"write outside loop locals {id}"
  return {p with values := p.values.map fun (k,x) => (k, if k == id then v else x)}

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
    let v ← scalar c locals (some 0) init
    locals := locals ++ [(d.id,v)]
  let head : Path := ⟨[],locals.map (fun (id,_) => (id, Val.var id)),[]⟩
  let cond ← test c head.values (some 0) guard
  let paths ← step (update c) (fork c) 128 body head
  let result ← ret.mapM (value c head)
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
