import ChecksumProgram
import Theseus.Library.Execution

namespace Theseus.Tests.SumInput

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem witness : OutcomeOf program (.normal 34) :=
  Library.Execution.witness 1200 (by decide +kernel)

#print axioms witness
end Theseus.Tests.SumInput
