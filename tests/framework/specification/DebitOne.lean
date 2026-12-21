import DebitSource
import Theseus.Library.Execution

/-! Replay the actual initial state independently of the scalar body
    proof. This file is elaborated afresh in each applicable arm. -/
namespace Debit
open Theseus Framework.SpecCheck

set_option maxRecDepth 8192 in
theorem paid : source.Actual 5 1 :=
  source.actualOfOutcome selected (fun _ => trivial)
    (Library.Execution.witness 160 (by decide +kernel))

end Debit
