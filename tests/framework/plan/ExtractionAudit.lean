import tests.framework.plan.ExtractionProposals
import tests.framework.AuditModules

namespace Theseus.Tests.Extraction.Audit
open Lean Framework Framework.Separation Logic.Indexed Library

#print axioms partition
#print axioms sound
#print axioms atTarget
#print axioms Link.exactly
#print axioms checked
#print axioms manual
#print axioms Scale.small
#print axioms Scale.larger
#print axioms Scale.directSmall
#print axioms Scale.directLarger
#print axioms Eager.prefixStore
#print axioms Eager.pointeeStore
#print axioms Eager.restoreRange
#print axioms Eager.lendRange
#print axioms Replay.prefixStore
#print axioms Replay.pointeeStore
#print axioms Replay.restoreRange
#print axioms Replay.lendRange

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [`Theseus.Applications.Spatial,`Theseus.Tests.Normalization,
    `Theseus.Framework.Separation.Hints,`Theseus.Tests.Extraction.Proposals]
  let bridge := [``slice.focus,``slice.join,``slice.split,``Unique.asset.borrow,
    ``ResourceLaw.applyStore,``Take.restore,``putBack]
  let proof := [``atTarget,``replay,``sound,``partition,``selected,``picked,``permute,
    ``flatten,``Link.exactly]
  checkPass env [``Eager.prefixStore,``Eager.pointeeStore,``Eager.restoreRange,``Eager.lendRange]
    (blocked ++ [`Theseus.Framework.Separation,``checked]) (``direct :: bridge)
  checkPass env [``Replay.prefixStore,``Replay.pointeeStore,``Replay.restoreRange,``Replay.lendRange]
    (``direct :: blocked) (``checked :: bridge ++ proof)
  checkPass env [``Scale.small,``Scale.larger] (``Scale.direct :: blocked) [``sound,``partition]
  checkPass env [``Scale.directSmall,``Scale.directLarger] (``sound :: blocked) [``Scale.direct]
  checkModules env [`Theseus.Framework.Separation,`Theseus.Framework.SeparationPlan,
    `tests.framework.plan.ExtractionSites,`tests.framework.plan.ExtractionReplay,
    `tests.framework.plan.ExtractionCalls,`tests.framework.plan.ExtractionControls,
    `tests.framework.plan.ExtractionScale] blocked
    [``generation,``duplicateId,``unique,``recovered,``emptyFrame,``manual,``repeated]
  checkModules env [`Theseus.Framework.SeparationHints,`tests.framework.plan.ExtractionProposals]
    [] [``Hints.plan,``Hints.inspect,``Proposals.larger]

end Theseus.Tests.Extraction.Audit
