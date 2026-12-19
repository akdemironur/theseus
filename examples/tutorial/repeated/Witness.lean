import AppProgram
import Theseus.Library.Execution

namespace App
open Theseus

theorem witness : OutcomeOf program (.normal 14) :=
  Library.Execution.witness 220 (by decide +kernel)

end App
