import Theseus.Library.Dynamic.Link
import Theseus.Library.Dynamic.Witness

namespace Theseus.Library.Dynamic

theorem exact_result (o : Outcome) : OutcomeOf program o ↔ o = .normal 30 :=
  ⟨only, fun h => h.symm ▸ witness⟩

theorem wrong_result {z : Int} (ne : z ≠ 30) :
    ¬ Logic.VerifiedMain program (· = z) (fun _ => False) := by
  intro bad
  exact ne (Outcome.normal.inj (bad.only witness)).symm

end Theseus.Library.Dynamic
