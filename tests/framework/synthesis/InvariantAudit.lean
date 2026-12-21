import InvariantControls
import tests.framework.AuditModules

/-! Follow both inferred invocations down to the universal step and
    the selected loop. Sharing the physical operations is intentional. -/
namespace Theseus.Tests.InvariantAudit
open Lean Framework.Invariant

set_option maxHeartbeats 6000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``RecurrenceSeries.traverse,``RecurrenceSeries.call,``RecurrenceSeries.invocation,
    ``RecurrenceChecksum.traverse,``RecurrenceChecksum.call,``RecurrenceChecksum.invocation]
  let rules := [``certified,``Laws.start,``Replay.advance,``Laws.advance,``Framework.VC.Plan.run]
  checkPass env [``InvariantSeries.invocation] (old ++ [`Theseus.Tests.InvariantList])
    (rules ++ [``InvariantSeries.traverse,``InvariantCases.scalarReplay,``RecurrenceCases.seriesSite])
  checkPass env [``InvariantList.invocation] (old ++ [`Theseus.Tests.InvariantSeries])
    (rules ++ [``InvariantList.traverse,``InvariantCases.listReplay,``RecurrenceCases.checksumSite])
  checkModules env [`Theseus.Framework.Invariant,`Theseus.Framework.InvariantProof,
      `Theseus.Framework.InvariantReplay,`InvariantCases,`InvariantList,`InvariantSeries,
      `InvariantControls] old [``infer,``InvariantControls.recheck,``InvariantControls.physical]

end Theseus.Tests.InvariantAudit
