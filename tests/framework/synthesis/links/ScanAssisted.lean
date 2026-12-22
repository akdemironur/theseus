import ScanTrace
import ScanHelper
import ScanLink

namespace Theseus.Tests.WindowClient
open WalkInput Logic Templates InferScan

theorem applyHelper (arm : Facts .scan) : LinkedCall :=
  Skipped.provide Skipped.generated arm

theorem assistedBody : LinkedCall := by infer_all .scan using applyHelper
theorem assistedMain : VerifiedMain program (· = 2) (fun _ => False) := close assistedBody

#print axioms assistedBody
#print axioms assistedMain

end Theseus.Tests.WindowClient
