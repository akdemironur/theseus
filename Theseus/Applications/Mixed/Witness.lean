import Theseus.Library.IntList.WithValue
import Theseus.Library.Unique.WithValue
import Theseus.Library.Execution

namespace Theseus.Applications.Mixed
open Library

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem waitingReachable : OutcomeOf IntList.withValue (.normal 41) :=
  initial_sound (Execution.completed 800 (by decide +kernel))

theorem tokenReachable : OutcomeOf Unique.withValue (.normal 42) :=
  initial_sound (Execution.completed 800 (by decide +kernel))

end Theseus.Applications.Mixed
