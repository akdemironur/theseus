import Theseus.Applications.HistoryGuard
import Theseus.Library.Mini.HistoryProgram
import Theseus.Library.Execution

namespace Theseus.Applications.Series
open Library Mini

set_option maxRecDepth 65536
set_option maxHeartbeats 25000000

theorem witness : OutcomeOf historyProgram (.normal 19) :=
  Execution.witness 8000 (by decide +kernel)

theorem guardedWitness : OutcomeOf historyGuard (.normal 41) :=
  Execution.witness 8000 (by decide +kernel)

end Theseus.Applications.Series
