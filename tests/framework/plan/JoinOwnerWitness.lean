import JoinOwnerLink
import Theseus.Library.Execution
import Theseus.Library.Unique.EventWitness

namespace GateJoin
open Theseus Library Library.Unique Campaign

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

private theorem done : run program 1200 (initial program) = some (.normal 27) :=
  Execution.completed 1200 (by decide +kernel)

theorem witness : OutcomeOf program (.normal 27) := initial_sound done

theorem disposal : ∃ a, AllocationTrace.Projection program .all (initial program)
    [.acquire ⟨a,false,1⟩,.release ⟨a,false,1⟩,.boundary []] (.final (.normal 27)) :=
  Events.moved_witness done (by decide +kernel)

theorem rejectThree : ¬ Logic.VerifiedMain program (· = 3) (fun _ => False) := by
  intro wrong
  cases Outcome.normal.inj (wrong.only witness)

#print axioms disposal
end GateJoin
