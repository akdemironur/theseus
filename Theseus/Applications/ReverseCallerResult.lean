import Theseus.Applications.ReverseCallerLink
import Theseus.Library.Reverse.Witness

namespace Theseus.Applications.Range
open Logic Library.Reverse

theorem automatedResult (o : Outcome) : OutcomeOf program o ↔ o = .normal 42 :=
  ⟨automated.only, fun eq => eq.symm ▸ witness⟩

end Theseus.Applications.Range
