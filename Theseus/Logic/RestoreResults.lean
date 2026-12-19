import Theseus.Logic.RestoreVerified
import Theseus.Logic.Witnesses

namespace Theseus.Logic

theorem restore_exact (o : Outcome) :
    OutcomeOf restore o ↔ o = .normal 79 ∨ o = .normal 83 := by
  refine ⟨restore_only, ?_⟩
  rintro (rfl | rfl)
  · exact restore_throw_witness
  · exact restore_return_witness

end Theseus.Logic
