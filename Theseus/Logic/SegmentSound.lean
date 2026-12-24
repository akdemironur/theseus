import Theseus.Behavior
import Theseus.Logic.Segment

namespace Theseus.Behavior

theorem exists_run (p : Program) (s : State) : ∃ ρ, Run p s ρ := by
  classical
  have total (x : State) : ∃ y, Step p .all x y ∨
      ((¬ ∃ u, Step p .all x u) ∧ y = x) := by
    by_cases h : ∃ u, Step p .all x u
    · obtain ⟨u, hu⟩ := h
      exact ⟨u, .inl hu⟩
    · exact ⟨x, .inr ⟨h, rfl⟩⟩
  let advance (x : State) := Classical.choose (total x)
  let ρ (n : Nat) : State := Nat.rec (motive := fun _ => State) s (fun _ x => advance x) n
  exact ⟨ρ, rfl, fun i => Classical.choose_spec (total (ρ i))⟩

end Theseus.Behavior

namespace Theseus.Logic
open Behavior RollbackTrace

/-- Eliminate a segment into an all-executions statement. Progress is a
    proof obligation here, even if the rules list no successors. -/
theorem Segment.sound {p : Program} {s t : State} {w : List Event}
    (h : Segment p s t w) (allow : State → State → Prop)
    (ok : ∀ x y, (∃ pre post, w = pre ++ observe x y ++ post) → allow x y) :
    MustReach p s t allow := by
  refine ⟨exists_run p s, ?_⟩
  induction h with
  | refl => exact fun _ run => ⟨0, run.1, by simp⟩
  | @next k vs m w _ _ obs _ ih =>
    intro ρ run
    have edge := run.2 0
    rw [run.1] at edge
    rcases edge with first | ⟨stuck, _⟩
    · have tail := ih _ first (by
        rintro x y ⟨pre, post, eq⟩
        exact ok x y ⟨w ++ pre, post, by simp only [eq, List.append_assoc]⟩)
      obtain ⟨n, hn, steps⟩ := tail (fun j => ρ (j+1)) ⟨rfl, fun j => run.2 (j+1)⟩
      refine ⟨n+1, hn, ?_⟩
      intro i hi
      cases i with
      | zero =>
        rw [run.1]
        exact ⟨first, ok _ _ ⟨[], _, by rw [obs _ first, List.nil_append]⟩⟩
      | succ j => exact steps j (Nat.lt_of_succ_lt_succ hi)
    · rcases progress p (.live k vs m) with ⟨_, hf⟩ | ⟨_, u, hu⟩
      · cases hf
      · exact False.elim (stuck ⟨u, step_sound hu⟩)

theorem To.sound {p : Program} {s t : State} (h : To p s t) :
    MustReach p s t (fun x y => observe x y = []) := by
  apply Segment.sound h
  rintro x y ⟨pre, post, eq⟩
  simp at eq
  exact eq.2.1

end Theseus.Logic
