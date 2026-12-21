import StackModel
import StackProgram
import Theseus.Framework.FiniteWitness

namespace BitStack
open Theseus

set_option maxHeartbeats 25000000 in
set_option maxRecDepth 8192 in
theorem witness : OutcomeOf program (.normal answer) := by
  cpp_finite_witness 1024

end BitStack
