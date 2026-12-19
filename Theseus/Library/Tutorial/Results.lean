import Theseus.Library.Tutorial.Link
import Theseus.Library.Tutorial.Witness

namespace Theseus.Library.Tutorial

theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨verified.only, fun h => h.symm ▸ witness⟩

theorem more_exact_result (o : Outcome) : OutcomeOf more o ↔ o = .normal 72 :=
  ⟨more_verified.only, fun h => h.symm ▸ more_witness⟩

/-- Adding the old score 11 to the returned bonus 28 gives a false postcondition. -/
theorem reject_old_score : ¬ Logic.VerifiedMain program (· = 39) (fun _ => False) := by
  intro bad
  have conflict := bad.only witness
  cases conflict

end Theseus.Library.Tutorial
