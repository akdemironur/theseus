import Theseus.Applications.CircularLink
import Theseus.Library.Ring.Witness

namespace Theseus.Applications.Circular
open Library.Ring Logic

theorem windowExact (o : Outcome) : OutcomeOf window o ↔ o = .normal 20 :=
  ⟨automaticWindow.only,fun h => h.symm ▸ witnessWindow⟩

theorem weightedExact (o : Outcome) : OutcomeOf weighted o ↔ o = .normal 50 :=
  ⟨automaticWeighted.only,fun h => h.symm ▸ witnessWeighted⟩

theorem rejectFull :
    ¬VerifiedMain window (· = 3) (fun _ => False) := by
  intro bad
  exact (by decide : (20 : Int) ≠ 3) (Outcome.normal.inj (bad.only witnessWindow))

theorem rejectPrefix :
    ¬VerifiedMain weighted (· = 30) (fun _ => False) := by
  intro bad
  exact (by decide : (50 : Int) ≠ 30) (Outcome.normal.inj (bad.only witnessWeighted))

end Theseus.Applications.Circular
