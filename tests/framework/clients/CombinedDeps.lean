import tests.framework.KernelDeps
import CombinedResults

/-! Inspect kernel dependencies in both directions at the link.
    The uninstantiated caller cannot import the concrete proofs.
    The two safety results must actually use the shifted providers.
    An execution cannot discharge either universal proof. -/
namespace Combined.Audit
open Lean Theseus Theseus.Tests Theseus.Logic Theseus.Framework Install
set_option maxHeartbeats 6000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let hidden := [`Combined.Install,`Combined.Reachable,`Owner.Move,`Owner.Install,
    `Owner.Provider,`Owner.Native,`OwnerDestroy,`OwnerReset,`ShiftTest,`Transported,
    ``Accumulator.concrete,``Accumulator.advance,``Library.Execution.witness,``RollbackTrace.record]
  let sources := [``Pair.ab,``Pair.ba,``Pair.a,``Pair.b,``Pair.clientAB,``Pair.clientBA]
  let publicRules := [``advance,``observe,``nested,``cleanup,``restore,``cross,``Owner.Client.send,
    ``Owner.Client.Ops.send,``Owner.Client.Laws.frame,``Owner.Destroy,``Accumulator.Spec.advance,
    ``Accumulator.Spec.get,``Accumulator.Client.Lifetime.leave,``Accumulator.Client.Lifetime.declare]
  checkPass env [``verify] (hidden ++ sources ++ [`Combined.Native]) publicRules
  let need := [``verify,``Native.Checked.initialState,``Header.Linked]
  checkPass env [``Native.clientAB] (hidden ++ [``Pair.clientBA,``Pair.ba])
    ([``Pair.ab,``Pair.clientAB] ++ need)
  checkPass env [``Native.clientBA] (hidden ++ [``Pair.clientAB,``Pair.ab])
    ([``Pair.ba,``Pair.clientBA] ++ need)

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let common := [``verify,``Owner.Move.transferRule,``started,``Install.issue,``Install.run,
    ``Indexed.issue_checked,``Transport.Shift.involution,``Header.Linked]
  let linked := fun (safe trace other : Name) (need : List Name) => do
    let ban := [other,`Combined.Reachable,`Owner.Reachable,``RollbackTrace.record,
      ``Library.Execution.witness,``LinkedShift.seven,``Pair.clientTransferB,``Pair.clientRecoverB]
    checkPass env [safe] ban ([``VerifiedMain.normal,``adequacy] ++ common ++ need)
    checkPass env [trace] ban ([``Owner.Client.Complete.observes,``closed_post] ++ common ++ need)
  linked ``safeAB ``traceAB ``Pair.clientBA [``Pair.clientAB,``Native.clientAB,``declareAB,
    ``lifeAB,``specAB,``destroyAB,``Owner.Native.combinedAB,``LinkedShift.destroy,
    ``Transported.destroy,``ShiftTest.mapB,``inverseB]
  linked ``safeBA ``traceBA ``Pair.clientAB [``Pair.clientBA,``Native.clientBA,``declareBA,
    ``lifeBA,``specBA,``destroyBA,``Owner.Native.combinedBA,``advanceBA,``LinkedShift.toBA,
    ``Transported.advance,``ShiftTest.mapA,``inverseA]

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let joined := fun (p other walk storage trace proof iffRoot outcome : Name) => do
    let ban := [other,`Combined.Install,`Combined.Native,``verify,``VerifiedMain,
      `Owner.Client,`Owner.Provider,`Accumulator,``Pair.a,``Pair.b,``Pair.ab,``Pair.ba]
    checkPass env [walk] ban [p,``RollbackTrace.record_sound]
    checkPass env [storage] ban [p,``AllocationTrace.record_sound]
    checkPass env [iffRoot] [other] [walk,trace]
    checkPass env [outcome] [other] [proof,walk,``VerifiedMain.only]
  joined ``Pair.clientAB ``Pair.clientBA ``Reachable.walkAB ``Reachable.storageAB
    ``traceAB ``verifiedAB ``walkAB_iff ``exactAB
  joined ``Pair.clientBA ``Pair.clientAB ``Reachable.walkBA ``Reachable.storageBA
    ``traceBA ``verifiedBA ``walkBA_iff ``exactBA
  checkPass env [``sameWalk] [] [``walkAB_iff,``walkBA_iff]

end Combined.Audit
