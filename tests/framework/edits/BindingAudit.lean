import BindingCount
import BindingReset
import ReceiptCount
import ReceiptReset
import tests.framework.KernelDeps

/-! The earlier receipt parents supply type comparisons only. Inspect the
    actual proof arguments, including the selected current declaration,
    fresh precondition, restored branch and replacement. -/
namespace BindingAudit
open Lean Theseus.Framework Theseus.Framework.Revalidate Theseus.Tests
set_option maxHeartbeats 16000000
set_option maxRecDepth 32768

private def args (e : Expr) (n : Name) (arity : Nat) : Except String (Array Expr) := do
  unless e.isAppOfArity n arity do throw s!"expected {n}/{arity}, got {e.getAppFn.constName?} at {e.getAppNumArgs}"
  return e.getAppArgs

private def splitAnd (e expected : Expr) : Except String Expr := do
  let c ← args e ``And.casesOn 5
  unless c[3]!.equal expected do throw "wrong source of branch evidence"
  let .lam _ _ (.lam _ _ out _) _ := c[4]! | throw "missing projections"
  return out

/-- Check the argument of every occurrence of a fully applied rule.
    For subterms underneath binders, mark the outer variables with
    distinct free variables before looking at the argument. -/
private def uses (e : Expr) (rule : Name) (arity index : Nat) (wanted : Expr) : Except String Unit := do
  let hit := fun t : Expr => t.isAppOfArity rule arity
  unless (e.find? hit).isSome do throw s!"missing {rule}"
  if (e.find? fun t => hit t && !t.getAppArgs[index]!.equal wanted).isSome then
    throw s!"wrong argument of {rule}"

private def inspect (ns : Name) (dag parent : Expr) (marks : Array Expr) : Except String Unit := do
  let .lam _ _ (.lam _ _ body _) _ := parent | throw "missing arguments"
  let .letE _ _ old (.letE _ _ now (.letE _ _ accepted cases _) _) _ := body
    | throw "missing retained, current or receipt binding"
  unless old.equal (mkApp dag (mkBVar 1)) do throw "different retained abstraction"
  unless now.equal (mkApp (mkConst (ns ++ `current)) (mkBVar 2)) &&
      accepted.isAppOfArity ``Plan.Accepted.mk 8 do throw "different current inputs"
  let call := (← args cases ``And.casesOn 5)[3]!
  let exchange ← args call ``Plan.Checked.exchange 12
  let gate ← args exchange[9]! (ns ++ `Current.valid) 4
  -- Innermost first, the context contains the receipt, current view,
  -- old node, current precondition and final argument.
  unless exchange[8]!.equal (mkBVar 2) && gate[3]!.equal (mkBVar 1) &&
      gate[0]!.equal (mkBVar 4) && exchange[10]!.equal (mkBVar 0) &&
      exchange[11]!.equal (mkBVar 3) && exchange[7]!.isConstOf (ns ++ `tape) do
    throw "detached exchange"
  let right ← splitAnd cases call
  let rest ← splitAnd right (mkBVar 0)
  let .letE _ _ recovered pair _ ← splitAnd rest (mkBVar 0) | throw "detached local result"
  let top ← args pair ``And.intro 4
  let inner ← args top[3]! ``And.intro 4
  unless recovered.equal (mkBVar 0) && top[2]!.equal (mkBVar 6) &&
      inner[3]!.equal (mkBVar 4) do throw "detached parent projections"
  let part := inner[2]!.instantiateRev marks
  let restored := marks.back!
  let current := marks[3]!
  if ns == `Count.Replay.Bound then
    uses part ``Count.Replay.Bound.editedShape 2 1 current
    uses part ``Count.Replay.Miss.branch 6 2 restored
    uses part ``Count.Counter.assign 17 3 (mkConst ``Pair.editA)
  else
    let proof := mkApp2 (mkConst ``OwnerReset.Replay.Bound.selected) marks[0]! current
    let sides ← args part ``And.intro 4
    let retained ← args sides[2]! ``OwnerReset.Replay.Retained.apply 9
    unless retained[2]!.equal restored && retained[5]!.equal proof do throw "detached retained cleanup"
    for (i,rule) in [(6,``OwnerReset.Replay.Bound.Current.record),
        (7,``OwnerReset.Replay.Bound.Current.position),(8,``OwnerReset.Replay.Bound.Current.cleanup)] do
      unless (← args retained[i]! rule 4)[3]!.equal current do throw "different cleanup view"
    uses sides[3]! ``OwnerReset.Replace.enter 18 11 proof
    uses sides[3]! ``OwnerReset.Replace.revised 10 3 proof
    uses sides[3]! ``OwnerReset.Replace.assign 13 0 (mkConst ``Pair.editB)

private def compare (env : Environment) (root prior : Name) (file : String) : CoreM Unit := do
  let some (.thmInfo th) := env.checked.get.find? root | throwError "missing parent"
  unless Kernel.isDefEqGuarded env {} th.type (← getConstInfo prior).type do
    throwError "different endpoint {root}"
  let src : System.FilePath := ← getFileName
  let dag ← ofExcept (ProofData.decode (← IO.FS.readFile (src.withFileName file)))
  let .ok _ := Kernel.check env {} dag | throwError "invalid proof DAG"
  let mut marks := #[]
  for _ in [:12] do marks := marks.push (mkFVar (← mkFreshFVarId))
  ofExcept (inspect root.getPrefix dag th.value marks)
  -- Beta reduction retains the proposition but loses the requested proof identity.
  let reduced := th.value.replace fun e =>
    if e.isApp && e.appFn!.equal dag then some (dag.bindingBody!.instantiate1 e.appArg!) else none
  let .error "different retained abstraction" := inspect root.getPrefix dag reduced marks
    | throwError "missed a replacement at the identical result type"
  -- An equivalent exchange can recompute the view instead of sharing
  -- the binding used by the parent. Require the actual shared edge.
  let ns := root.getPrefix
  let detached := th.value.replace fun e =>
    if e.isAppOfArity (ns ++ `Current.valid) 4 then
      some (mkApp e.appFn! (mkApp (mkConst (ns ++ `current)) e.getAppArgs[0]!))
    else none
  for mutant in [reduced,detached] do
    let .ok inferred := Kernel.check env {} mutant | throwError "control changed typing"
    unless Kernel.isDefEqGuarded env {} inferred th.type do throwError "control changed endpoint"
  let .error "detached exchange" := inspect ns dag detached marks
    | throwError "missed the unshared binder"
  logInfo m!"{root} matches {prior} and uses {file} with current evidence"

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  compare env ``Count.Replay.Bound.exchanged ``Count.Replay.exchanged "count.dag.json"
  compare env ``OwnerReset.Replay.Bound.exchanged ``OwnerReset.Replay.exchanged "reset.dag.json"

  let old := [``Count.Replay.parent,``OwnerReset.Replay.parent,
    ``Count.Replay.exchanged,``OwnerReset.Replay.exchanged,`Observers,
    ``ProofRecall.applyChecked,``ProofData.decode,``File.propose,``Plan.encode,
    ``OwnerReset.Replay.edited,``OwnerReset.Replay.destructor]
  let ranking := [``Plan.resolve,``Policy.choose,``Plan.Checked]
  let fresh := [``BindingRead.matches,``BindingRead.sound,``BindingRead.projected,
    ``BindingRead.substitution,``BindingRead.read,``focus_at,``World.Settled,``Plan.capture]
  let exchange := [``Plan.Checked.exchange,``Plan.Checked.reopen,``Plan.Checked.use,
    ``Plan.Checked.revalidate,``Plan.coverage,``Plan.readBack] ++ fresh
  for gate in [``Count.Replay.Bound.Current.valid,``OwnerReset.Replay.Bound.Current.valid] do
    checkPass env [gate] (old ++ ranking) fresh
  checkPass env [``Count.Replay.Bound.Current.enclosing] (old ++ ranking)
    [``BindingRead.sound,``Count.Replay.Bound.Outline]
  checkPass env [``OwnerReset.Replay.Bound.Current.source] (old ++ ranking)
    [``BindingRead.sound,``OwnerReset.Replay.Bound.Current.enclosing,
      ``OwnerReset.Replay.Bound.Outline,``focus_at]
  checkPass env [``Count.Replay.Bound.exchanged] (``Pair.editB :: ``Count.Counter.increment :: old)
    (exchange ++ [``Count.Replay.Bound.current,``Count.Replay.Bound.Current.valid,
      ``Count.Replay.Bound.editedShape,``Count.Replay.Bound.Current.enclosing,
      ``Count.Replay.Bound.tape,``Count.Replay.Miss.branch,``Count.Replay.Miss.mk,
      ``Count.Readable.compare,``Count.Cursor.advance,``Count.Counter.assign,``Count.Counter.target,
      ``Count.Counter.read,``Pair.a,``Pair.editA])
  checkPass env [``OwnerReset.Replay.Bound.exchanged] (``Pair.editA :: ``OwnerReset.Replace.dropOld :: old)
    (exchange ++ [``OwnerReset.Replay.Bound.current,``OwnerReset.Replay.Bound.Current.valid,
      ``OwnerReset.Replay.Bound.selected,``OwnerReset.Replay.Bound.Current.source,
      ``OwnerReset.Replay.Bound.Current.enclosing,``OwnerReset.Replay.Bound.Current.position,
      ``OwnerReset.Replay.Bound.Current.cleanup,``OwnerReset.Replay.Bound.tape,
      ``OwnerReset.Replay.Retained.apply,``OwnerReset.Replay.Retained.mk,
      ``OwnerReset.Nested.enter,``OwnerReset.Nested.body,``OwnerReset.Nested.teardown,
      ``OwnerReset.Replace.revised,``OwnerReset.Replace.capture,``OwnerReset.Replace.dropSaved,
      ``OwnerReset.Replace.assign,``OwnerReset.Replace.newExit,``Pair.b,``Pair.editB])
  checkPass env [``Count.Replay.Bound.scopeRejected,``Count.Replay.Bound.refRejected,
      ``OwnerReset.Replay.Bound.swappedRejected,``OwnerReset.Replay.Bound.crossedRejected]
    (old ++ ranking) [``BindingRead.read,``Count.Replay.Bound.refChange,
      ``Count.Replay.Bound.scopeChange,``OwnerReset.Replay.Bound.swapped]

end BindingAudit
