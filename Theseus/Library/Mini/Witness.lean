import Theseus.Library.Mini.Program
import Theseus.Library.Execution

/-! Independent reachability witness for the linked rollback and retry client. -/
namespace Theseus.Library.Mini

set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

theorem witness : OutcomeOf program (.normal 42) :=
  Execution.witness 8100 (by decide +kernel)

end Theseus.Library.Mini
