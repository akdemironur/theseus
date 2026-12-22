import Program
import Theseus.Library.Execution
import Theseus.Library.Unique.EventWitness

namespace Campaign
open Theseus Library Library.Unique

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

private theorem done : run program 1200 (initial program) = some (.normal 42) :=
  Execution.completed 1200 (by decide +kernel)

theorem witness : OutcomeOf program (.normal 42) := initial_sound done
theorem disposal : ∃ a, AllocationTrace.Projection program .all (initial program)
    [.acquire ⟨a,false,1⟩,.release ⟨a,false,1⟩,.boundary []] (.final (.normal 42)) :=
  Events.moved_witness done (by decide +kernel)

#print axioms witness
#print axioms disposal
end Campaign
