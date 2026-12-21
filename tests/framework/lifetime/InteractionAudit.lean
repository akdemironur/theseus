import InteractionLink
import Theseus.Library.Mini.Witness
import tests.framework.AuditParts

/-! Each caller uses its chosen rollback proof through the copy and
    append branches. A successful publish has a separate destructor
    from the one on the failed temporary. -/
namespace GrowthReplay.InteractionLink
open Lean Theseus Tests Library Library.Mini Framework.LifetimeGrowth

theorem directAnswer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨directVerified.only,fun eq => eq.symm ▸ witness⟩

theorem inferredLoopAnswer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨inferredLoopVerified.only,fun eq => eq.symm ▸ witness⟩

theorem composedCleanupAnswer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨composedCleanupVerified.only,fun eq => eq.symm ▸ witness⟩

theorem bothAnswer (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨bothVerified.only,fun eq => eq.symm ▸ witness⟩

#print axioms directAnswer
#print axioms inferredLoopAnswer
#print axioms composedCleanupAnswer
#print axioms bothAnswer

set_option maxHeartbeats 24000000
open InteractionCleanup Applications.Rebuild

run_meta do
  let env ← getEnv
  let original := [``GrowthReplay.execute,``GrowthReplay.install,
    ``Mini.implementation,``Mini.destructor,``Push.implementation,``Reserve.implementation]
  let previous := [``Applications.Rebuild.attempt,``Applications.Rebuild.fill,``finish_prefix,
    ``last_failed,``Applications.Rebuild.fail,``Applications.Rebuild.unwind,
    ``Scan.Frame.unwindFrom,``Scan.Frame.dropTemp]
  let noResult := [``witness,``initial_sound]
  let manual := [``InteractionCleanup.manual]
  let composed := [``InteractionCleanup.composed,``GrowthReplay.retire,``GrowthReplay.suffix,
    ``AtFree.releaseTable,``beforeFree,``IndexedCut.bind]
  let directLoop := [``InteractionLoop.explicit,``copy_prefix,``Scan.loop]
  let derived := [``InteractionLoop.inferred,``InteractionLoop.inferredLoop,``InteractionLoop.traverse,
    ``InteractionLoop.reserve,``Framework.SeparateLoop.budget]
  let core := [``GrowthReplay.enter,``usingPlan.retire]
  checkPass env manual (noResult ++ original ++ previous ++ composed)
    (core ++ [``Destruction.body])
  checkPass env [``InteractionCleanup.composed]
    (noResult ++ original ++ previous ++ manual ++ [``Destruction.body])
    (composed ++ [``GrowthReplay.enter,``retirement,``Logic.Indexed.heap.exchange])
  let operations := [``InteractionCleanup.direct,``InteractionCleanup.inferredLoop,
    ``InteractionCleanup.composedCleanup,``InteractionCleanup.both]
  let factory := [``InteractionClient.factory,``InteractionClient.wrapper,
    ``InteractionClient.push,``InteractionClient.reserve,``InteractionClient.release,
    ``InteractionClient.install,``InteractionClient.complete,``runClient,``Caller.complete,
    ``Caller.rollbackRule,``Caller.reuseRule,``Caller.close]
  let common := [``InteractionCleanup.run,``InteractionCleanup.fill,``refuseLast,``recover,
    ``InteractionCleanup.unwind,``Framework.Retirement.raised,``Applications.Rebuild.commit,
    ``no_table,``publish_storage,``refund,``GrowthReplay.enter,``Header.Linked]
  checkPass env [``InteractionClient.complete]
    (original ++ previous ++ noResult ++ operations ++ manual ++ composed ++ directLoop ++ derived) factory
  for (op,spec,proof,verified,answer,loop,cleanup) in
      [(``InteractionCleanup.direct,``directSpec,``direct,``directVerified,``directAnswer,false,false),
       (``InteractionCleanup.inferredLoop,``inferredLoopSpec,``inferredLoop,``inferredLoopVerified,``inferredLoopAnswer,true,false),
       (``InteractionCleanup.composedCleanup,``composedCleanupSpec,``composedCleanup,``composedCleanupVerified,``composedCleanupAnswer,false,true),
       (``InteractionCleanup.both,``bothSpec,``both,``bothVerified,``bothAnswer,true,true)] do
    let need := common ++ (if loop then derived else directLoop) ++
      (if cleanup then composed else manual)
    let banned := original ++ previous ++ operations.erase op ++
      (if loop then directLoop else derived) ++ (if cleanup then manual else composed)
    checkPass env [spec] (noResult ++ banned)
      (op :: ``InteractionCleanup.spec :: ``IndexedCut.rule :: need)
    checkPass env [verified] (noResult ++ banned)
      (op :: proof :: ``Caller.Complete.verified :: factory ++ need)
    checkPass env [answer] banned [verified,``witness,``Logic.VerifiedMain.only]

run_meta do
  checkParts (← getEnv)
    [`InteractionClient,`InteractionLink,`InteractionCleanup,`InteractionCleanupFill,`InteractionCleanupRun]
    [``GrowthReplay.execute,``GrowthReplay.install,``witness] [``InteractionCleanup.reject,
      ``InteractionClient.factory,``directVerified,``inferredLoopVerified,``composedCleanupVerified,``bothVerified]

end GrowthReplay.InteractionLink
