import StampMain
import RevisedMain
import Theseus.Library.Execution

namespace Stamp
open Theseus

theorem before : OutcomeOf original (.normal 42) :=
  Library.Execution.witness 600 (by decide +kernel)
theorem afterEdit : OutcomeOf changed (.normal 42) :=
  Library.Execution.witness 600 (by decide +kernel)

end Stamp
