import ScanTrace
import ScanManual
import ScanLink

namespace Theseus.Tests.WindowClient
open WalkInput Logic Templates Remove InferScan

theorem hand (arm : Facts .scan) : LinkedCall :=
  Skipped.provide Skipped.manual arm

theorem explicitBody : LinkedCall :=
  hand (assemble .scan
    (explicitPart (capStart .scan) (capNext .scan))
    (explicitPart (fieldsStart .scan) (fieldsNext .scan))
    (manualDrop .scan))

theorem templateBody : LinkedCall := hand (direct .scan)
theorem mathBody : LinkedCall := by infer_all .scan using hand
theorem rankBody : LinkedCall := by omit_rank .scan using hand
theorem invariantBody : LinkedCall := by omit_invariant .scan using hand
theorem fieldsBody : LinkedCall := by omit_fields .scan using hand

theorem explicitMain : VerifiedMain program (· = 2) (fun _ => False) := close explicitBody
theorem templateMain : VerifiedMain program (· = 2) (fun _ => False) := close templateBody
theorem mathMain : VerifiedMain program (· = 2) (fun _ => False) := close mathBody
theorem rankMain : VerifiedMain program (· = 2) (fun _ => False) := close rankBody
theorem invariantMain : VerifiedMain program (· = 2) (fun _ => False) := close invariantBody
theorem fieldsMain : VerifiedMain program (· = 2) (fun _ => False) := close fieldsBody

#print axioms explicitMain
#print axioms templateMain
#print axioms mathMain
#print axioms rankMain
#print axioms invariantMain
#print axioms fieldsMain

end Theseus.Tests.WindowClient
