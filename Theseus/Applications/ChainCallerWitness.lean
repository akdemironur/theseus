import Theseus.Library.IntList.Interleaved
import Theseus.Library.Execution

namespace Theseus.Applications.Lists
open Library Library.IntList

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem reachable : OutcomeOf interleaved (.normal 17) :=
  initial_sound (Execution.completed 1600 (by decide +kernel))

end Theseus.Applications.Lists
