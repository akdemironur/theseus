import Theseus.Applications.ReusingLink
import Theseus.Library.Mini.Witness

namespace Theseus.Applications.Reusing
open Library.Mini

theorem exactResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨verified.only,fun h => h.symm ▸ witness⟩

theorem rejectEarly {n : Int} (early : 1 ≤ n ∧ n ≤ 4) :
    ¬ Logic.VerifiedMain program (· = n) (fun _ => False) := by
  intro wrong
  have equality := Outcome.normal.inj (wrong.only witness)
  omega

end Theseus.Applications.Reusing
