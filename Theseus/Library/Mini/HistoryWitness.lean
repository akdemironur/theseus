import Theseus.Library.Mini.HistoryProgram
import Theseus.Library.Execution

/-! Reachability in the imported transition system, independent of
the method and history derivations. -/
namespace Theseus.Library.Mini.History

set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

theorem witness : OutcomeOf historyProgram (.normal 19) :=
  Execution.witness 8000 (by decide +kernel)

end Theseus.Library.Mini.History
