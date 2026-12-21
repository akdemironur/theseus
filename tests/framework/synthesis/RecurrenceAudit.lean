import tests.framework.KernelDeps
import RecurrenceControls
import RecurrenceSeriesCall
import RecurrenceCall

namespace Theseus.Tests.RecurrenceAudit
open Lean Framework.Recurrence RecurrenceCases RecurrenceSource
set_option maxHeartbeats 6000000

#print axioms Pair.normalize
#print axioms Pair.preserve
#print axioms Pair.closed
#print axioms Pair.unique
#print axioms Bound.origin
#print axioms Bound.atUpdate
#print axioms Bound.apply
#print axioms Slots.execute
#print axioms intervalDrop
#print axioms pairDrop
#print axioms picks
#print axioms seriesRead
#print axioms seriesIncrement
#print axioms checksumIncrement
#print axioms checksumRead
#print axioms seriesFormula
#print axioms checksumFormula
#print axioms seriesSafe
#print axioms checksumSafe
#print axioms checksumStep
#print axioms seriesStep
#print axioms RecurrenceChecksum.Balance.extend
#print axioms RecurrenceChecksum.stale
#print axioms RecurrenceChecksum.wrongTerminal
#print axioms RecurrenceChecksum.call
#print axioms RecurrenceSeries.call
#print axioms RecurrenceControls.directSeries
#print axioms RecurrenceControls.directChecksum
#print axioms RecurrenceControls.wrongOrder
#print axioms RecurrenceControls.staleStride
#print axioms RecurrenceControls.missingProgress
#print axioms RecurrenceControls.capture
#print axioms RecurrenceControls.unsafeIntermediate
#print axioms RecurrenceControls.lastSafe
#print axioms RecurrenceControls.noUnboundedEncoding
#print axioms RecurrenceControls.boundedEncoding
#print axioms RecurrenceControls.aliasRejected

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let independent := [`Theseus.Tests.RecurrenceControls,``Logic.VerifiedMain]
  let common := [``program,``generate,``recognize,``Bound.apply,``Slots.execute,``Pair.preserve,
    ``Pair.normalize,``Logic.Indexed.Rule]
  checkPass env [``RecurrenceSeries.invocation]
    ([`Theseus.Tests.RecurrenceChecksum,``checksumDecl,``updated] ++ independent)
    ([``seriesDecl,``seriesSite,``old,``seriesStep,``seriesSafe,``RecurrenceSeries.traverse,
      ``RecurrenceSeries.guard,``RecurrenceSeries.body,``RecurrenceSeries.call] ++ common)
  checkPass env [``RecurrenceChecksum.framed]
    ([`Theseus.Tests.RecurrenceSeries,``seriesDecl,``old] ++ independent)
    ([``checksumDecl,``checksumSite,``updated,``checksumStep,``checksumSafe,
      ``RecurrenceChecksum.invocation,``RecurrenceChecksum.call,``RecurrenceChecksum.run,
      ``RecurrenceChecksum.traverse,``RecurrenceChecksum.pointers,``RecurrenceChecksum.body,
      ``RecurrenceChecksum.pairUnderNode,``Logic.Indexed.Rule.frame] ++ common)
  checkPass env [``Pair.closed] [``program,``generate,``Slots.execute]
    [``Pair.initial,``Pair.preserve,``Pair.normalize]
  checkPass env [``RecurrenceControls.tooLarge] [``Slots.execute] []

end Theseus.Tests.RecurrenceAudit
