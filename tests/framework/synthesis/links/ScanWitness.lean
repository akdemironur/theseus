import ScanProgram
import Theseus.Library.Execution

namespace Theseus.Tests.WalkInput

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem witness : OutcomeOf program (.normal 2) :=
  Library.Execution.witness 1000 (by decide +kernel)

#print axioms witness

end Theseus.Tests.WalkInput
