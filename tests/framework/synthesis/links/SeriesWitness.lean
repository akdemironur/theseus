import SeriesProgram
import Theseus.Library.Execution

namespace Theseus.Tests.SeriesInput

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem witness : OutcomeOf program (.normal 74) :=
  Library.Execution.witness 600 (by decide +kernel)

#print axioms witness
end Theseus.Tests.SeriesInput
