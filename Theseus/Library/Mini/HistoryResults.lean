import Theseus.Library.Mini.HistoryClientLink
import Theseus.Library.Mini.HistoryWitness

namespace Theseus.Library.Mini.History

theorem exactResult (o : Outcome) : OutcomeOf historyProgram o ↔ o = .normal 19 :=
  ⟨clientVerified.only,fun h => h.symm ▸ witness⟩

/-- Clearing removes the elements. A subsequent reserve on the empty
vector still changes its capacity. -/
theorem reject_previous :
    ¬Logic.VerifiedMain historyProgram (· = 12) (fun _ => False) := by
  intro wrong
  have := Outcome.normal.inj (wrong.only witness)
  omega

end Theseus.Library.Mini.History
