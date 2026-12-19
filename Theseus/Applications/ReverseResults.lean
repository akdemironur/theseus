import Theseus.Applications.ReverseLink
import Theseus.Library.Reverse.Witness

namespace Theseus.Applications.Range
open Library.Reverse

theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨only, fun h => h.symm ▸ witness⟩

theorem wrong_result {z : Int} (ne : z ≠ 42) :
    ¬ Logic.VerifiedMain program (· = z) (fun _ => False) := by
  intro bad
  exact ne (Outcome.normal.inj (bad.only witness)).symm

end Theseus.Applications.Range
