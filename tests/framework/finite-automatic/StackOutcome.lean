import StackLink
import StackWitness
import Theseus.Framework.FiniteOutcome

namespace BitStack
open Theseus

theorem classified : ∀ o : Outcome, OutcomeOf program o ↔ o = .normal answer := by
  cpp_finite_outcome linked with witness

end BitStack
