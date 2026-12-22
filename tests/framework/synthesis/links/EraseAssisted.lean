import EraseFold
import RemoveMode

namespace Theseus.Tests.InferWipe
open Templates

theorem helper : EraseHelper.Law := by
  intro v xs
  fail_if_success cpp_aux_lookup
  cpp_aux

theorem applyHelper (arm : Facts .erase) : Templates.Erase.Goal :=
  realize helper arm

theorem assistedBody : Templates.Erase.Goal := by infer_all .erase using applyHelper
theorem assistedMain : Main := EraseHelper.caller assistedBody

#print axioms helper
#print axioms assistedBody
#print axioms assistedMain

end Theseus.Tests.InferWipe
