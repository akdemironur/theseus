import Theseus.Library.Dynamic.Program
import Theseus.Library.Execution
import Theseus.Library.Dynamic.EventWitness

/-! Independent existence witness for the imported dynamic client. -/

namespace Theseus.Library.Dynamic

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem witness : OutcomeOf program (.normal 30) :=
  Execution.witness 300 (by decide +kernel)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
theorem event_witness :
    ∃ j, AllocationTrace.Projection program .all (initial program)
      [.acquire ⟨j,true,5⟩, .release ⟨j,true,5⟩, .boundary []] (.final (.normal 30)) :=
  AllocationTrace.array_witness (Execution.completed 300 (by decide +kernel)) (by decide +kernel)

end Theseus.Library.Dynamic
