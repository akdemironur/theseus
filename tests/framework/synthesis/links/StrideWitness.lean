import StrideProgram
import Theseus.Library.Execution

namespace Theseus.Tests.StrideInput

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem witness : OutcomeOf program (.normal 22) :=
  Library.Execution.witness 300 (by decide +kernel)

#print axioms witness
end Theseus.Tests.StrideInput
