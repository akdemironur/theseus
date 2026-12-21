import CountAudit
import CountReached
import tests.framework.AuditModules

/-! Check the closed machine proof separately from the open indexed call.
The two endpoints share the selected provider and its traversal. Neither
may use a previously constructed example memory or any control proof. -/
namespace Theseus.Tests.CountReachAudit
open Lean Framework.Algorithm.Count

#print axioms CountStack.reached
#print axioms CountAtSite.rule
#print axioms CountStack.noReplay
#print axioms Validation.sound
#print axioms Silent.diamond

/-- For these intermediate proofs require actual references in the body.
The names of the types and premises are also traversed by checkPass. -/
private def proofUses (root : Name) (expected : List Name) : CoreM Unit := do
  let .thmInfo t ← getConstInfo root | throwError "missing theorem {root}"
  let used := t.value.getUsedConstants
  for name in expected do
    unless used.contains name do throwError "proof of {root} lacks {name}"

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  -- Only the selected syntax and the independent input specifications are shared.
  -- CoreLife.outgoing itself uses step, so ban whole-run witnesses here.
  let prior := [``CountExpressions.rule,``CountExpressions.witness,``CountRuns.witness,
    ``CountRuns.contract,``CountRuns.instanceCall,`Theseus.Tests.CountCallSelection.invoke,
    `Theseus.Tests.CountControls,`Theseus.Tests.SeekSchema,`Theseus.Library.Search.implementation,
    `Theseus.Applications.Seek,`Theseus.Library.Execution,``Theseus.run,``Theseus.initial_sound]
  let fixtures := [``CountRuns.memory,``CountRuns.range,``CountRuns.input,``CountRuns.prepared,
    ``CountExpressions.memory,``CountExpressions.range,``CountExpressions.input,
    ``CountExpressions.prepared,``CountExpressions.operands,``CountAtSite.fixture,
    ``CountAtSite.exactRange,``CountAtSite.atOriginal,``CountAtSite.shifted]
  let controls := [``CountAtSite.wrongOrder,``CountAtSite.sharedField,``CountAtSite.wrongOwner,
    ``CountAtSite.stale,``CountStack.noReplay]
  let ban := prior ++ fixtures ++ controls
  let selected := [``CountCallSelection.agreement,``CountCallSelection.decision,
    ``CountCallSelection.fromBody,``CountSelection.exactSelection,``CountSelection.accepted,
    ``CountAtSite.arguments,``Accepted.provider,``Operations.traverse,``Operations.body,
    ``Operations.compare,``Operations.branch,``Ready.increment,``Ready.finish]
  for root in [``CountAtSite.evaluate,``CountAtSite.rule] do
    proofUses root [``CountCallSelection.decision,``CountCallSelection.agreement,``CountAtSite.arguments]
  proofUses ``CountAtSite.evaluate [``Operations.evaluate]
  proofUses ``CountAtSite.rule [``Spec.apply]
  proofUses ``CountStack.preparedStack [``CountStack.arrays,``CountStack.ptrSigned,
    ``CountStack.ptrUnsigned,``CountStack.objSigned,``CountStack.objUnsigned]
  proofUses ``CountStack.retireAll [``Silent.sound]
  proofUses ``CountStack.reached [``CountStack.preparedStack,``CountStack.firstCall,
    ``CountStack.secondCall,``CountStack.thirdCall,``CountStack.fourthCall,
    ``CountStack.retireAll,``CountStack.Round.next,``Framework.LifetimeComposition.progress]
  for root in [``CountStack.firstCall,``CountStack.secondCall,
      ``CountStack.thirdCall,``CountStack.fourthCall] do
    proofUses root [``CountStack.runOne,``CountStack.recover]
  -- No operational witness can discharge the independent framed rule.
  checkPass env [``CountAtSite.rule]
    ([``CountAtSite.evaluate,``Operations.evaluate,`Theseus.Tests.CountStack,`Theseus.Tests.Silent] ++ ban)
    ([``CountExpressions.site,``Spec.apply,``Accepted.implementation,``Operations.generic,
      ``Operations.invoke,``Final.restore] ++ selected)
  -- Check the complete invocation on one stack, from entry through cleanup.
  checkPass env [``CountStack.reached] ([``CountAtSite.rule,``Spec.apply] ++ ban)
    ([``CountStack.preparedStack,``CountStack.retireAll,``CountStack.singleWrite,
      ``Silent.sound,``Silent.diamond,``Logic.To.fork,``CoreLife.mem_outgoing,
      ``Validation.locate?,``Validation.sound,``Validation.attached_sound,
      ``CountAtSite.evaluate,``Operations.evaluate,``Logic.Arguments.call3_last,
      ``Framework.LifetimeComposition.progress] ++ selected)
  -- The stale-cursor test has its own path to the post-call memory and the
  -- lookup check. Neither the closed conclusion nor the fixture suffices.
  checkPass env [``CountStack.noReplay] ([``CountStack.reached] ++ prior ++ fixtures)
    [``CountStack.rawI,``Validation.locate?]
  checkModules env [`CountPaths,`CountValidation,`CountAtSite,`CountStack,`CountSeries,`CountReached]
    prior ([``CountStack.reached,``CountAtSite.rule,``CountAtSite.fixture,
      ``CountAtSite.atOriginal,``CountAtSite.shifted] ++ controls)

end Theseus.Tests.CountReachAudit
