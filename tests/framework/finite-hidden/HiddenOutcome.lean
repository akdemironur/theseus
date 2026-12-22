import HiddenLink
import OpenWitness
import Theseus.Framework.FiniteOutcome

namespace BitStack.Abstract
open Theseus

theorem classified : ∀ o : Outcome, OutcomeOf program o ↔ o = .normal answer := by
  cpp_finite_outcome linked with witness

end BitStack.Abstract
