import ChecksumLink
import ChecksumEffects
import ChainCompareManual

namespace Theseus.Tests.SumClient
open SumProof Logic Templates

theorem applyPhysical (arm : Facts .checksum) : LinkedCall :=
  realize inferredFrame ChainCompare.byHand arm

theorem physicalBody : LinkedCall := by infer_all .checksum using applyPhysical
theorem physicalMain : VerifiedMain SumInput.program (· = 34) (fun _ => False) := close physicalBody

#print axioms physicalBody
#print axioms physicalMain
end Theseus.Tests.SumClient
