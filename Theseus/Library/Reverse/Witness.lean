import Theseus.Library.Reverse.Program
import Theseus.Library.Execution

/-! A single concrete path. The universal argument has no dependency on this file. -/
namespace Theseus.Library.Reverse

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem witness : OutcomeOf program (.normal 42) :=
  Execution.witness 400 (by decide +kernel)

end Theseus.Library.Reverse
