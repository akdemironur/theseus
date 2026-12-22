import ChecksumLink
import ChainCompareManual
import RemoveMode

namespace Theseus.Tests.SumClient
open SumProof Logic Templates Remove

theorem hand (arm : Facts .checksum) : LinkedCall :=
  realize manualFrame ChainCompare.byHand arm

theorem explicitBody : LinkedCall :=
  hand (assemble .checksum
    (explicitPart (capStart .checksum) (capNext .checksum))
    (explicitPart (fieldsStart .checksum) (fieldsNext .checksum))
    (manualDrop .checksum))

theorem templateBody : LinkedCall := hand (direct .checksum)
theorem mathBody : LinkedCall := by infer_all .checksum using hand
theorem rankBody : LinkedCall := by omit_rank .checksum using hand
theorem invariantBody : LinkedCall := by omit_invariant .checksum using hand
theorem fieldsBody : LinkedCall := by omit_fields .checksum using hand

theorem explicitMain : VerifiedMain SumInput.program (· = 34) (fun _ => False) := close explicitBody
theorem templateMain : VerifiedMain SumInput.program (· = 34) (fun _ => False) := close templateBody
theorem mathMain : VerifiedMain SumInput.program (· = 34) (fun _ => False) := close mathBody
theorem rankMain : VerifiedMain SumInput.program (· = 34) (fun _ => False) := close rankBody
theorem invariantMain : VerifiedMain SumInput.program (· = 34) (fun _ => False) := close invariantBody
theorem fieldsMain : VerifiedMain SumInput.program (· = 34) (fun _ => False) := close fieldsBody

#print axioms explicitMain
#print axioms templateMain
#print axioms mathMain
#print axioms rankMain
#print axioms invariantMain
#print axioms fieldsMain

end Theseus.Tests.SumClient
