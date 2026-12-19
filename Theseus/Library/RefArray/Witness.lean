import Theseus.Library.Execution
import Theseus.Library.RefArray.Numbers
import Theseus.Library.RefArray.Objects

namespace Theseus.Library.RefArray

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witnessNumbers : OutcomeOf numbers (.normal 42) :=
  Execution.witness 1000 (by decide +kernel)

theorem witnessObjects : OutcomeOf objects (.normal 20) :=
  Execution.witness 1000 (by decide +kernel)

end Theseus.Library.RefArray
