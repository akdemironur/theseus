import Theseus.Applications.RestoreResults
import Theseus.Applications.RecoverWitness
import Theseus.Logic.Witnesses

namespace Theseus.Applications.Restoration
open Logic Library.Guard

theorem launchExact (o : Outcome) :
    OutcomeOf restore o ↔ o = .normal 79 ∨ o = .normal 83 := by
  refine ⟨only launch, ?_⟩
  rintro (rfl | rfl)
  · exact restore_throw_witness
  · exact restore_return_witness

theorem sampleExact (o : Outcome) :
    OutcomeOf recovered o ↔ o = .normal 38 ∨ o = .normal 193 := by
  refine ⟨only linked, ?_⟩
  rintro (rfl | rfl)
  · exact onThrow
  · exact onReturn

end Theseus.Applications.Restoration
