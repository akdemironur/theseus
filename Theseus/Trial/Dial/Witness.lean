import Theseus.Trial.Dial.Client

namespace Theseus.Trial.Dial

set_option maxRecDepth 32768 in
theorem witness : OutcomeOf program (.normal 15) :=
  initial_sound (fuel := 250) (by
    -- Project only a normal exit, so kernel evaluation needs equality on Option Int.
    suffices ∀ o : Option Outcome, (match o with
      | some (.normal n) => some n
      | _ => none) = some 15 → o = some (.normal 15) from this _ (by decide +kernel)
    intro o h
    split at h <;> simp_all)

theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 15 := by
  refine ⟨only, ?_⟩
  rintro rfl
  exact witness

end Theseus.Trial.Dial
