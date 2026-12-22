import HiddenLink

namespace BitStack.Abstract.LiveCalls
open Lean Meta
open Theseus.Logic.Source Theseus.Framework.Finite

/-- Only contract a head redex. In particular an unused local definition
    contributes no operations to the checked sequence. -/
def peel : Nat → Expr → MetaM Expr
  | 0, _ => throwError "exceeded head-reduction limit"
  | n+1, e =>
    match e.getAppFn with
    | .const name _ => if name == ``id && e.getAppNumArgs == 2 then peel n e.appArg! else pure e
    | .mdata _ b => peel n (mkAppN b e.getAppArgs)
    | .letE _ _ v b _ => peel n (mkAppN (b.instantiate1 v) e.getAppArgs)
    | .lam .. => if e.isApp then peel n e.headBeta else pure e
    | _ => pure e

private structure Row where
  field : Name
  key : String
  before : Int
  after : Int
  response : Int

/-- Independent trace from finite/client.cpp and finite/stack.hpp.
    The word starts at 0. Opening introduces the marker bit, pushing
    shifts it, a full push leaves 5 unchanged and popping empty returns 2. -/
private def expected : List Row :=
  [⟨``Table.create,  "stack_open",  0, 1, 1⟩,
   ⟨``Table.step,    "push_zero",   1, 2, 1⟩,
   ⟨``Table.step,    "push_one",    2, 5, 1⟩,
   ⟨``Table.step,    "push_zero",   5, 5, 0⟩,
   ⟨``Table.step,    "stack_size",  5, 5, 2⟩,
   ⟨``Table.step,    "stack_pop",   5, 2, 1⟩,
   ⟨``Table.step,    "stack_pop",   2, 1, 0⟩,
   ⟨``Table.step,    "stack_pop",   1, 1, 2⟩,
   ⟨``Table.release, "stack_close", 1, 0, 0⟩]

def inputs (e : Expr) (name : Name) (arity : Nat) : MetaM (Array Expr) := do
  let t ← peel 256 e
  unless t.isAppOfArity name arity do
    throwError "expected {name}/{arity}, saw {t.getAppFn.constName?}/{t.getAppNumArgs}"
  return t.getAppArgs

private def same (label : String) (e wanted : Expr) : MetaM Unit := do
  unless ← isDefEq e wanted do
    throwError "{label} expected {wanted}, saw {e}"

/-- Proof irrelevance makes definitional equality insufficient for the receiver. -/
private def uses (e receiver : Expr) : MetaM Bool := do
  return (← peel 256 e) == receiver

private def mismatch (r : Row) (key before after response : Expr) : MetaM (Option String) := do
  unless ← isDefEq key (toExpr r.key) do return some "key"
  unless ← isDefEq before (toExpr r.before) do return some "before"
  unless ← isDefEq after (toExpr r.after) do return some "after"
  unless ← isDefEq response (toExpr r.response) do return some "response"
  return none

/-- Follow the continuation argument only. For a resumed call, n is the
    previous post-state and v is the pre-state requested by the projection.
    The rule receives both values and an equality proof. -/
private def consume (p table cur : Expr) (r : Row) (src : Theseus.Stmt)
    (cell : String) (idx : Nat) : MetaM Expr := do
  let .seq [.decl slot (.call loc abi [.var arg x])] := src
    | throwError "row {idx} expects one reference call"
  unless abi == Theseus.Logic.refName r.key && x == cell do
    throwError "row {idx} disagrees with projected entry"
  let first := idx == 0
  let a ← if first then inputs cur ``Main.call 24 else inputs cur ``Resume.call 30
  unless ← uses a[0]! p do throwError "wrong program at row {idx}"
  same "result declaration" a[1]! (toExpr slot.id)
  same "operand" a[3]! (toExpr cell)
  same "call site" (mkApp (mkConst ``Theseus.Info.atLoc) a[4]!) (toExpr loc.atLoc)
  same "operand site" (mkApp (mkConst ``Theseus.Info.atLoc) a[5]!) (toExpr arg.atLoc)
  if let some bad ← mismatch r a[2]! a[11]! a[12]! a[13]! then
    throwError "wrong call {bad} at row {idx}"
  if !first then same "requested pre-state" a[19]! (toExpr r.before)
  let spec ← peel 256 a[if first then 17 else 20]!
  let args ← inputs spec r.field (if first then 6 else if r.field == ``Table.step then 10 else 8)
  unless (← uses args[5]! table) && (← uses args[4]! p) &&
      (← isDefEq args[3]! (mkConst ``api)) && args[2]!.isConstOf ``Theseus.Logic.RefSpec do
    throwError "wrong public projection at row {idx}"
  let t ← inputs (← inferType spec) ``Theseus.Logic.RefSpec 5
  unless ← uses t[0]! p do throwError "wrong projected program"
  if let some bad ← mismatch r t[1]! t[2]! t[3]! t[4]! then
    throwError "wrong projected {bad} at row {idx}"
  if idx == 3 then
    let wrong := {r with response := 1}
    unless (← mismatch wrong t[1]! t[2]! t[3]! t[4]!) == some "response" do
      throwError "accepted a successful push into a full stack"
    let ty ← inferType table
    withLocalDeclD `other ty fun other => do
      let dead := mkLet `unused ty args[5]! other
      let swapped := mkApp (mkLambda `x .default ty (mkBVar 0)) dead
      unless (← uses swapped other) && !(← uses swapped table) do
        throwError "counted the unused reference to the caller's table"
    logInfo "rejected successful full push and same-type table swap with dead reference"
  logInfo m!"{idx} {loc.atLoc} {r.field} {r.key} {r.before} -> {r.after} returns {r.response}"
  return a.back!

set_option maxRecDepth 4096 in
def inspect (caller entryName start : Name) (entryBody : Theseus.Stmt) (blockArg : Fin 3) :
    MetaM Unit := do
  let .thmInfo ci ← getConstInfo caller | throwError "missing caller"
  let .block (.seq [.decl cell (.lit _ 0)] :: body) := entryBody
    | throwError "expected zero-initialized storage"
  unless body.length == expected.length + 1 do throwError "wrong entry length"
  let [.ret (some _)] := body.drop expected.length | throwError "expected trailing return"
  lambdaBoundedTelescope ci.value 3 fun xs proof => do
    let #[p,startProof,spec] := xs | throwError "expected program, entry, public table"
    let top ← inputs proof ``Hidden.use 7
    unless ← uses top[5]! spec do throwError "wrong abstract interface"
    let bodyProof := mkApp2 top[6]! (mkConst ``states) (mkConst ``encode)
    lambdaBoundedTelescope (← peel 256 bodyProof) 1 fun h run => do
      let #[table] := h | throwError "expected unpacked table"
      let root ← inputs run start 5
      unless (← uses root[0]! p) && (← uses root[3]! startProof) do throwError "wrong entry binder"
      same "entry" (mkApp (mkConst ``Theseus.Stmt.block) root[blockArg.val]!) (mkConst entryName)
      let init ← inputs root[4]! ``Main.declare 13
      same "storage" init[1]! (toExpr cell.id)
      same "initializer" init[7]! (toExpr (0 : Int))
      let mut cur := init.back!
      for r in expected, src in body, idx in [:expected.length] do
        cur ← consume p table cur r src cell.id idx
      let done ← inputs cur ``Resume.finish 9
      same "released storage" done[3]! (toExpr (0 : Int))
      lambdaBoundedTelescope (← peel 256 done.back!) 1 fun kept tail => do
        let ret ← peel 256 tail
        unless kept.size == 1 && ret.isAppOf ``Finish.ret do throwError "expected final return"
      logInfo m!"{caller} checked 9 public calls through Resume.finish and Finish.ret"

set_option maxHeartbeats 16000000 in
run_meta inspect ``caller ``entryBody ``Theseus.Framework.PublicEntry.begin entryBody 1

end BitStack.Abstract.LiveCalls
