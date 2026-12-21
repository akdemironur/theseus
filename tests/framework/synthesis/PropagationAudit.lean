import PropagationControls
import tests.framework.AuditModules

namespace Theseus.Tests.PropagationAudit
open Lean Framework.Propagation PropagationCases

#print axioms PropagationStride.rule
#print axioms PropagationSeries.traverse
#print axioms PropagationErase.clear
#print axioms PropagationScan.scan
#print axioms PropagationReverse.operation
#print axioms PropagationChecksum.traverse

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let ban := [`Theseus.Tests.PropagationControls,`Theseus.Tests.InvariantSeries,
    `Theseus.Tests.InvariantList,`Theseus.Tests.RecurrenceSeries.traverse,
    `Theseus.Tests.RecurrenceChecksum.traverse,`Theseus.Applications.Nodes.stableTurn,
    `Theseus.Library.IntList.reverse_loop,`Theseus.Tests.AuxiliaryReverse.operation,
    `WhileSearch.scan,`Erase.clearAll]
  let need := [``PropagationCases.checked,``success,``accepted,``Verified.step,``Verified.read]
  checkPass env [``PropagationStride.rule] ban (need ++ [``PropagationStride.add,``Verified.stop])
  checkPass env [``PropagationSeries.traverse] ban (need ++ [``RecurrenceSeries.body,``Verified.stop])
  checkPass env [``PropagationErase.clear] ban (need ++ [``Erase.oneMore,``PropagationErase.advance])
  checkPass env [``PropagationScan.scan] ban (need ++ [``PropagationScan.terminal,``Verified.cover])
  checkPass env [``PropagationReverse.operation] ban (need ++ [``PropagationReverse.executeTurn,
    ``AuxiliaryCases.generated,``Library.IntList.reverse_step])
  checkPass env [``PropagationChecksum.traverse] ban (need ++ [``RecurrenceChecksum.body,
    ``PropagationChecksum.retirement])
  checkModules env [`Theseus.Framework.Propagation,`Theseus.Framework.PropagationProof,
    `PropagationCases,`PropagationStride,`PropagationSeries,`PropagationErase,
    `PropagationScan,`PropagationReverse,`PropagationChecksum,`PropagationControls] []
    [``source,``comparison,``pending,``deleted,``fixed,``PropagationControls.widened,
      ``PropagationControls.excluded,``PropagationControls.unprovedGhost,
      ``PropagationControls.changedStride,``PropagationControls.stalled,
      ``PropagationControls.terminal,``PropagationControls.overlap,
      ``PropagationControls.staleGeneration,``PropagationControls.overflow]

end Theseus.Tests.PropagationAudit
