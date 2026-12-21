import Program
import GuardPopInput
import Theseus.Library.Execution
import Theseus.Library.Unique.EventWitness

/-! Reachability and allocation order use the native programs alone.
    Check identifiers at acquisition and release, including empty exit. -/
open Theseus Library AllocationTrace
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

namespace GuardMove
open Campaign

private theorem fixed : run program 1200 (initial program) = some (.normal 27) :=
  Execution.completed 1200 (by decide +kernel)

theorem witness : OutcomeOf program (.normal 27) := initial_sound fixed
theorem disposal : ∃ a, Projection program .all (initial program)
    [.acquire ⟨a,false,1⟩,.release ⟨a,false,1⟩,.boundary []] (.final (.normal 27)) :=
  Unique.Events.moved_witness fixed (by decide +kernel)

#print axioms witness
#print axioms disposal
end GuardMove

namespace GuardPop

private theorem fixed : run program 2000 (initial program) = some (.normal 39) :=
  Execution.completed 2000 (by decide +kernel)

theorem witness : OutcomeOf program (.normal 39) := initial_sound fixed

private def order : List Event → Bool
  | [.acquire ⟨a,false,1⟩,.acquire ⟨b,false,1⟩,.release x,.release y,.boundary []] =>
    decide (a ≠ b ∧ x = ⟨a,false,1⟩ ∧ y = ⟨b,false,1⟩)
  | _ => false

theorem disposal : ∃ a b, a ≠ b ∧ Projection program .all (initial program)
    [.acquire ⟨a,false,1⟩,.acquire ⟨b,false,1⟩,.release ⟨a,false,1⟩,.release ⟨b,false,1⟩,
      .boundary []] (.final (.normal 39)) := by
  have path := record_sound (mode := .all) fixed
  have events : order (record program 2000 (initial program)) = true := by decide +kernel
  unfold order at events
  split at events
  · rename_i a b x y trace
    obtain ⟨apart,rfl,rfl⟩ := of_decide_eq_true events
    exact ⟨a,b,apart,trace ▸ path⟩
  · contradiction

#print axioms witness
#print axioms disposal
end GuardPop
