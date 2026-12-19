import Theseus.Library.Ring.Window
import Theseus.Library.Ring.Weighted
import Theseus.Library.Execution

/-! Independent existence checks for the selected clients. -/
namespace Theseus.Library.Ring

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

theorem witnessWindow : OutcomeOf window (.normal 20) :=
  Execution.witness 2800 (by decide +kernel)

theorem witnessWeighted : OutcomeOf weighted (.normal 50) :=
  Execution.witness 3700 (by decide +kernel)

/-- A full-push rejection would leave 10 at the front, causing the
    window client's third check to fail. The successful trace refutes
    that universal prediction. -/
theorem reject_preserved_front :
    ¬ (∀ o, OutcomeOf window o → o = .normal 3) := by
  intro wrong
  exact (by decide : (20 : Int) ≠ 3) (Outcome.normal.inj (wrong _ witnessWindow))

/-- Iterating over the first four insertions would produce 30. -/
theorem reject_first_four :
    ¬ (∀ o, OutcomeOf weighted o → o = .normal 30) := by
  intro wrong
  exact (by decide : (50 : Int) ≠ 30) (Outcome.normal.inj (wrong _ witnessWeighted))

end Theseus.Library.Ring
