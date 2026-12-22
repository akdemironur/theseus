import EraseSchedule
import RemoveMode

namespace Theseus.Tests.InferWipe
open Templates

/-- Compute every VC's range contents by processing the actual
descending indices. The optional frame projection is a separate theorem. -/
theorem applyPhysical (arm : Facts .erase) : Templates.Erase.Goal :=
  run arm Layout.model (fun _ _ => rfl) (fun _ => rfl)

theorem physicalBody : Templates.Erase.Goal := by infer_all .erase using applyPhysical
theorem physicalMain : Main := EraseHelper.caller physicalBody

#print axioms physicalBody
#print axioms physicalMain
#print axioms Layout.completed
#print axioms Layout.changedGeneration
#print axioms Layout.wrongOffset

end Theseus.Tests.InferWipe
