import ChecksumLink
import RemoveMode

namespace Theseus.Tests.SumClient
open SumProof Logic Templates

theorem helper : ChainCompare.Law := by
  intro γ xs b
  fail_if_success cpp_aux_lookup
  cpp_aux

theorem applyHelper (arm : Facts .checksum) : LinkedCall :=
  realize manualFrame helper arm

theorem assistedBody : LinkedCall := by infer_all .checksum using applyHelper
theorem assistedMain : VerifiedMain SumInput.program (· = 34) (fun _ => False) := close assistedBody

#print axioms helper
#print axioms assistedBody
#print axioms assistedMain

end Theseus.Tests.SumClient
