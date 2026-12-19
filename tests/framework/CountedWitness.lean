import Program
import Theseus.Library.Execution
open Theseus
namespace Budget

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
theorem seen : OutcomeOf program (.normal 16) :=
  Library.Execution.witness 500 (by decide +kernel)

end Budget
