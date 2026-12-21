import StackInstall
import OpenWitness
import Theseus.Framework.FiniteOutcome

namespace StackCase
open Theseus

theorem classified : ∀ o : Outcome, OutcomeOf BitStack.program o ↔ o = .normal 20120111 := by
  cpp_finite_outcome linked with BitStack.witness

end StackCase
