import StackLink
import StackWitness
import Theseus.Framework.FiniteOutcome

/-! Vary one input or one requested conclusion at a time. The successful
    application uses the same terms as the failed checks, with the original
    certificate and target restored. -/
namespace BitStack.Controls
open Theseus

theorem repaired : ∀ o : Outcome, OutcomeOf program o ↔ o = .normal answer := by
  fail_if_success cpp_finite_outcome caller with witness
  fail_if_success cpp_finite_outcome linked with caller
  fail_if_success
    have _wrongProgram : ∀ o : Outcome, OutcomeOf header o ↔ o = .normal answer := by
      cpp_finite_outcome linked with witness
  fail_if_success
    have _wrongAnswer : ∀ o : Outcome, OutcomeOf program o ↔ o = .normal (answer + 1) := by
      cpp_finite_outcome linked with witness
  cpp_finite_outcome linked with witness

end BitStack.Controls
