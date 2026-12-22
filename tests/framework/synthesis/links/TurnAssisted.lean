import TurnOperation
import RemoveMode

namespace Theseus.Tests.InferTurn
open Templates

theorem helper : ChainCompare.Law := by
  intro γ xs b
  fail_if_success cpp_aux_lookup
  cpp_aux

theorem applyHelper (arm : Facts .reverse) : Reverse.Goal :=
  realize manualFrame helper arm

theorem assistedBody : Reverse.Goal := by infer_all .reverse using applyHelper
theorem assistedMain : ChainCompare.Reverse := ChainCompare.caller assistedBody

#print axioms helper
#print axioms assistedBody
#print axioms assistedMain

end Theseus.Tests.InferTurn
