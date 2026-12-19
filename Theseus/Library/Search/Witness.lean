import Theseus.Library.Execution
import Theseus.Library.Search.Pointer
import Theseus.Library.Search.Cursor

namespace Theseus.Library.Search

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witnessPointer : OutcomeOf pointer (.normal 1) :=
  Execution.witness 800 (by decide +kernel)

theorem witnessCursor : OutcomeOf cursor (.normal 2) :=
  Execution.witness 800 (by decide +kernel)

end Theseus.Library.Search
