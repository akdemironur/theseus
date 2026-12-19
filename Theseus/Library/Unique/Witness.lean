import Theseus.Library.Unique.ProgramA
import Theseus.Library.Unique.ProgramB
import Theseus.Library.Dynamic.EventWitness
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

private def moved : List Event → Bool
  | [.acquire ⟨a,false,1⟩,.release x,.boundary []] => decide (x = ⟨a,false,1⟩)
  | _ => false

theorem historyA : ∃ a, Projection programA .all (initial programA)
    [.acquire ⟨a,false,1⟩,.release ⟨a,false,1⟩,.boundary []] (.final (.normal 42)) := by
  have sound := record_sound (mode := .all) completedA
  have tested : moved (record programA 400 (initial programA)) = true := by decide +kernel
  unfold moved at tested
  split at tested
  · rename_i a x eq
    obtain rfl := of_decide_eq_true tested
    rw [eq] at sound
    exact ⟨a,sound⟩
  · contradiction

private def order : List Event → Bool
  | [.acquire ⟨a,false,1⟩,.acquire ⟨b,false,1⟩,.release x,.acquire ⟨c,false,1⟩,
      .release y,.release z,.boundary []] =>
    decide (a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ x = ⟨a,false,1⟩ ∧ y = ⟨c,false,1⟩ ∧ z = ⟨b,false,1⟩)
  | _ => false

/-- Assignment replaces the first object, explicit reset disposes the
third and unwinding destroys the released and readopted second object. -/
theorem historyB : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Projection programB .all (initial programB)
      [.acquire ⟨a,false,1⟩,.acquire ⟨b,false,1⟩,.release ⟨a,false,1⟩,.acquire ⟨c,false,1⟩,
       .release ⟨c,false,1⟩,.release ⟨b,false,1⟩,.boundary []] (.final (.normal 20)) := by
  have sound := record_sound (mode := .all) completedB
  have tested : order (record programB 1200 (initial programB)) = true := by decide +kernel
  unfold order at tested
  split at tested
  · rename_i a b x c y z eq
    obtain ⟨ab,ac,bc,rfl,rfl,rfl⟩ := of_decide_eq_true tested
    rw [eq] at sound
    exact ⟨a,b,c,ab,ac,bc,sound⟩
  · contradiction

end Theseus.Library.Unique
