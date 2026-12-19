import SeriesList
import SeriesStamp
import Theseus.Library.Execution

namespace Series
open Theseus

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem observed : OutcomeOf stamp (.normal 42) :=
  Library.Execution.witness 500 (by decide +kernel)

theorem reached : OutcomeOf list (.normal 23) :=
  Library.Execution.witness 2000 (by decide +kernel)

end Series
