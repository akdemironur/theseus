import Theseus.Library.Dynamic.Program
import Theseus.Library.Execution

/-! Independent existence witness for the imported dynamic client. -/

namespace Theseus.Library.Dynamic

set_option maxRecDepth 32768 in
set_option maxHeartbeats 2000000 in
theorem witness : OutcomeOf program (.normal 30) :=
  Execution.witness 300 (by decide +kernel)

end Theseus.Library.Dynamic
