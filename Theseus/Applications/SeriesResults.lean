import Theseus.Applications.SeriesLink
import Theseus.Applications.SeriesWitness

namespace Theseus.Applications.Series
open Library.Mini Logic

theorem exactResult (o : Outcome) : OutcomeOf historyProgram o ↔ o = .normal 19 :=
  ⟨clientVerified.only,fun eq => eq.symm ▸ witness⟩

theorem exactBranch (o : Outcome) : OutcomeOf historyGuard o ↔ o = .normal 41 :=
  ⟨guardedVerified.only,fun eq => eq.symm ▸ guardedWitness⟩

theorem reject_previous : ¬VerifiedMain historyProgram (· = 12) (fun _ => False) := by
  intro incorrect
  exact (by decide : (19 : Int) ≠ 12) (Outcome.normal.inj (incorrect.only witness))

theorem reject_fallback : ¬VerifiedMain historyGuard (· = 9) (fun _ => False) := by
  intro incorrect
  exact (by decide : (41 : Int) ≠ 9) (Outcome.normal.inj (incorrect.only guardedWitness))

end Theseus.Applications.Series
