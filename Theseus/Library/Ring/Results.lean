import Theseus.Library.Ring.WindowVerified
import Theseus.Library.Ring.WeightedVerified
import Theseus.Library.Ring.Witness

/-! Only this last combination uses both the symbolic all-steps
results and the independent existence paths. -/
namespace Theseus.Library.Ring

theorem window_iff (o : Outcome) : OutcomeOf window o ↔ o = .normal 20 :=
  ⟨onlyWindow, fun eq => eq.symm ▸ witnessWindow⟩

theorem weighted_iff (o : Outcome) : OutcomeOf weighted o ↔ o = .normal 50 :=
  ⟨onlyWeighted, fun eq => eq.symm ▸ witnessWeighted⟩

end Theseus.Library.Ring
