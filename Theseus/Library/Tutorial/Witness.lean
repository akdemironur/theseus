import Theseus.Run
import Theseus.Library.Tutorial.Program
import Theseus.Library.Tutorial.More

/-! One execution of each caller, independent of both symbolic proofs. -/
namespace Theseus.Library.Tutorial

set_option maxRecDepth 32768

theorem witness : OutcomeOf program (.normal 42) :=
  initial_sound (fuel := 150) (by rfl)

theorem more_witness : OutcomeOf more (.normal 72) :=
  initial_sound (fuel := 150) (by rfl)

end Theseus.Library.Tutorial
