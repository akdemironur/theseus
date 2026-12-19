import Theseus.Library.Execution
import Theseus.Library.Search.Pointer
import Theseus.Library.Search.Cursor
import Theseus.Applications.SeekGuarded

namespace Theseus.Applications.SeekClient
open Library Library.Search

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witnessPointer : OutcomeOf pointer (.normal 1) :=
  Execution.witness 800 (by decide +kernel)

theorem witnessCursor : OutcomeOf cursor (.normal 2) :=
  Execution.witness 800 (by decide +kernel)

theorem witnessGuarded : OutcomeOf guardedProgram (.normal 0) :=
  Execution.witness 1200 (by decide +kernel)

end Theseus.Applications.SeekClient
