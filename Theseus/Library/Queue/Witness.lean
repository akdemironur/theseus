import Theseus.Library.Queue.A
import Theseus.Library.Queue.B
import Theseus.Library.Execution

/-! One checked path for each independent client. -/
namespace Theseus.Library.Queue

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem witnessA : OutcomeOf clientA (.normal 0) :=
  Execution.witness 1200 (by decide +kernel)

theorem witnessB : OutcomeOf clientB (.normal 20) :=
  Execution.witness 700 (by decide +kernel)

end Theseus.Library.Queue
