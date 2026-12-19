import Theseus.Library.Unique.ProgramA
import Theseus.Library.Unique.ProgramB
import Theseus.Library.Unique.EventWitness
import Theseus.Library.Execution

/-! Reachability and lifetime ordering for the two separately linked programs. -/
namespace Theseus.Library.Unique
open AllocationTrace
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

private theorem completedA : run programA 400 (initial programA) = some (.normal 42) :=
  Execution.completed 400 (by decide +kernel)

private theorem completedB : run programB 1200 (initial programB) = some (.normal 20) :=
  Execution.completed 1200 (by decide +kernel)

theorem witnessA : OutcomeOf programA (.normal 42) := initial_sound completedA
theorem witnessB : OutcomeOf programB (.normal 20) := initial_sound completedB

theorem historyA : ∃ a, Projection programA .all (initial programA)
    [.acquire ⟨a,false,1⟩,.release ⟨a,false,1⟩,.boundary []] (.final (.normal 42)) :=
  Events.moved_witness completedA (by decide +kernel)

theorem historyB : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Projection programB .all (initial programB)
      [.acquire ⟨a,false,1⟩,.acquire ⟨b,false,1⟩,.release ⟨a,false,1⟩,.acquire ⟨c,false,1⟩,
       .release ⟨c,false,1⟩,.release ⟨b,false,1⟩,.boundary []] (.final (.normal 20)) :=
  Events.order_witness completedB (by decide +kernel)

end Theseus.Library.Unique
