import Theseus.Library.Dynamic.EventWitness
import Theseus.Library.Execution
import Theseus.Library.IntList.Program

/-! Independent witnesses for one complete execution of list.cpp. -/
namespace Theseus.Library.IntList
open AllocationTrace

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

private theorem completed : run program 1200 (initial program) = some (.normal 42) :=
  Execution.completed 1200 (by decide +kernel)

theorem witness : OutcomeOf program (.normal 42) := initial_sound completed

private def order : List Event → Bool
  | [.acquire ⟨a,false,1⟩, .acquire ⟨b,false,1⟩, .acquire ⟨c,false,1⟩,
     .release x, .release y, .release z, .boundary []] =>
    decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      x = ⟨a,false,1⟩ ∧ y = ⟨b,false,1⟩ ∧ z = ⟨c,false,1⟩)
  | _ => false

/-- The first allocated node is popped from the reversed list. On
early return the second list is destroyed before the first. -/
theorem history : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Projection program .all (initial program)
      [.acquire ⟨a,false,1⟩, .acquire ⟨b,false,1⟩, .acquire ⟨c,false,1⟩,
       .release ⟨a,false,1⟩, .release ⟨b,false,1⟩, .release ⟨c,false,1⟩, .boundary []]
      (.final (.normal 42)) := by
  have sound := record_sound (mode := .all) completed
  have tested : order (record program 1200 (initial program)) = true := by decide +kernel
  unfold order at tested
  split at tested
  · rename_i a b c x y z eq
    obtain ⟨ab,ac,bc,rfl,rfl,rfl⟩ := of_decide_eq_true tested
    rw [eq] at sound
    exact ⟨a,b,c,ab,ac,bc,sound⟩
  · contradiction

end Theseus.Library.IntList
