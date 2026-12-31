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
  isFor : Bool := false
  deriving Repr, BEq, Inhabited, Lean.ToExpr

/-- Both the user-supplied invariant and discovery use this positional
    layout. Each write sees only the preceding versions of the array. -/
def Path.renderState (q : Path) (origin : String) (signed : List String)
    (render : Array String → Bool → Val → Except String String) :
    Except String (Array String × String) := do
  let mut vs := #[origin]
  for (i,x) in q.writes do
    vs := vs.push ("(" ++ vs.back! ++ ".set " ++ (← render vs false i) ++ " " ++ (← render vs true x) ++ ")")
  let values ← q.values.mapM fun (id,v) => render vs (signed.contains id) v
  return (vs, "(" ++ String.intercalate ", " (vs.back! :: values) ++ ")")

/-- Reconstruct the branch tree in source order. Every leaf must account
    for its entire path and both continuations of a split must exist. -/
def branches (sweep : String) (finish : Path → Except String (List String))
    (branch : Path → Val → Except String (List String × String)) :
    Nat → List Path → Except String (List String)
  | 0, _ => throw "path depth limit"
  | fuel+1, paths => do
    if let [q] := paths then
      unless q.tests.isEmpty do throw "uncovered path"
      return [sweep, "mut_ready \"successor\""] ++ (← finish q)
    let (test,yes,no) ← splitPaths paths Path.tests fun q tail => {q with tests := tail}
    let some q := paths.head? | throw "empty paths"
    let (cuts,cond) ← branch q test
    return [sweep, "mut_ready \"branch\""] ++ cuts ++ ["apply Runs.branch " ++ cond,
      "case guard => " ++ sweep, "case positive =>", "  intro"] ++
      indent (← branches sweep finish branch fuel yes) ++ ["case negative =>", "  intro"] ++
      indent (← branches sweep finish branch fuel no)

/-- Propagate signedness along loop-carried copies. A value loaded
    from the array may contain arbitrary signed data. -/
def Plan.signedLocals (p : Plan) (seed : List String) (initial := true) : List String := Id.run do
  let updates := (if initial then p.locals else []) ++ p.paths.flatMap (·.values)
  let mut ints := seed
  for _ in p.locals do
    for (id,v) in updates do
      if !ints.contains id && signed ints v then ints := id :: ints
  return ints
where
  signed (ids : List String) : Val → Bool
    | .var id => ids.contains id
    | .read .. => true
    | .lit n => n < 0
    | .op _ l r => signed ids l || signed ids r

private def value (c : Context) (p : Path) := scalar c p.values (some p.writes.length)

private def fork (c : Context) (p : Path) (e : Expr) : Except String (Bool → Path) := do
  let v ← test c p.values (some p.writes.length) e
  return fun b => {p with tests := p.tests ++ [(v,b)]}

private def update (c : Context) (allowPostfix : Bool) (p : Path) (e : Expr) : Except String Path := do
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
    | .unary i op post (.var h id) => do
      -- Only an expression statement discards the value before the update.
      if post && !allowPostfix then throw s!"unsupported update at {e.info.atLoc}"
      shape i .int (if post then .prvalue else .lvalue)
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
  let (setup, guard, iteration, isFor) ← match before.getLast? with
    | some (.loop guard body .skip true) => pure ([], guard, body, false)
    | some (.block [pre, .loop guard body incr true]) => do
      if many then throw "expected one while loop"
      -- Only symbolic execution joins these statements. Each body path
      -- carries its own locals and write history into the increment.
      pure (← sequence 128 [pre], guard, Stmt.seq [body, incr], true)
    | _ => throw (if many then "expected one while loop" else "expected one while or for loop")
  let outer := before.dropLast
  let mut locals := []
  for stmt in outer ++ setup do
    let .decl d init := stmt | throw "expected initialized locals before the loop"
    unless d.ty == .int && !d.isRef do throw "expected a local integer"
    if d.id.isEmpty || d.id == "this" || params.contains d.id || (locals.lookup d.id).isSome then
      throw s!"invalid local identifier {d.id}"
    let v ← scalar c locals (some 0) init
    locals := locals ++ [(d.id,v)]
  let head : Path := ⟨[],locals.map (fun (id,_) => (id, Val.var id)),[]⟩
  let cond ← test c head.values (some 0) guard
  let paths ← step (update c (!many)) (fork c) 128 iteration head
  -- A return after the loop can read only locals from the enclosing block.
  let result ← ret.mapM (value c {head with values := head.values.take outer.length})
  return ⟨params, ptr.id, len, (ints.erase len).head?, locals, cond, paths,
    params.length + locals.length, result, isFor⟩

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
