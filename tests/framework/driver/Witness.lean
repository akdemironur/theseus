import AppProgram
import Theseus.Library.Execution

namespace App
open Theseus

theorem witness : OutcomeOf program (.normal 42) :=
  Library.Execution.witness 150 (by decide +kernel)

end App
