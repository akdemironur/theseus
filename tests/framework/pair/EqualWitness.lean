import EqualStep
import EqualRefuse
import Theseus.Library.Execution

/-! Fresh execution evidence independent of all contracts and bindings. -/
namespace Accumulator.Client.Capacity
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem stepWitness : OutcomeOf Pair.equalStep (.normal 4) :=
  Library.Execution.witness 256 (by decide +kernel)

theorem refuseWitness : OutcomeOf Pair.equalRefuse (.normal 10) :=
  Library.Execution.witness 256 (by decide +kernel)

#print axioms stepWitness
#print axioms refuseWitness
end Accumulator.Client.Capacity
