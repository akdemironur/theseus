import PhysicalInvoke
import ScanLink

namespace Theseus.Tests.WindowClient
open WalkInput Logic InferScan

theorem physicalBody : LinkedCall := by infer_all .scan using PhysicalScan.invoke
theorem physicalMain : VerifiedMain program (· = 2) (fun _ => False) := close physicalBody

#print axioms physicalBody
#print axioms physicalMain

end Theseus.Tests.WindowClient
