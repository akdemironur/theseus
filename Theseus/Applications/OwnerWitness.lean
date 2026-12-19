import Theseus.Library.Unique.Interleaved
import Theseus.Library.Execution

namespace Theseus.Applications.Owning
open Library Library.Unique

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem reachable : OutcomeOf interleaved (.normal 47) :=
  initial_sound (Execution.completed 1100 (by decide +kernel))

end Theseus.Applications.Owning
