import DebitSource
import Theseus.Library.Execution

namespace Debit
open Theseus Logic Framework.SpecCheck

set_option maxRecDepth 8192 in
theorem paidTwo : source.Actual 5 2 :=
  source.actualOfOutcome selected (fun _ => trivial)
    (Library.Execution.witness 160 (by decide +kernel))

/- Change only the implementation. Paying three returns two. -/
cpp_check_spec changedCode on source against exactly checks (.counterexample 5 2) :=
  by cpp_spec [paidTwo, exactly, Fits, target]

theorem badImplementation : ¬Correct source exactly :=
  refuted changedCode

theorem violatesIntent : source.Actual 5 2 ∧ ¬exactly.observe 5 2 :=
  ⟨paidTwo, by cpp_spec [exactly]⟩

end Debit
