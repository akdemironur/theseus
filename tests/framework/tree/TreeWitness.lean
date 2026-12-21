import TreeProgram
import Theseus.Library.Execution

namespace Theseus.Tests.TreeWitness
open TreeInput

#eval run program 1500 (initial program)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem path : OutcomeOf program (.normal 3) :=
  Library.Execution.witness 1500 (by decide +kernel)

#print axioms path
end Theseus.Tests.TreeWitness
