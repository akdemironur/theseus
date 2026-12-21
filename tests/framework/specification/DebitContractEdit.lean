import DebitOne

namespace Debit
open Theseus Logic Framework.SpecCheck

/- Change only the postcondition. The original debit run returns one. -/
cpp_check_spec changedPost on source against cheaper checks (.counterexample 5 1) :=
  by cpp_spec [paid, cheaper, exactly, Fits]

theorem badSpecification : ¬Correct source cheaper :=
  refuted changedPost

theorem distinguished : exactly.Allows 5 1 ∧ ¬cheaper.post 5 1 := by
  cpp_spec [cheaper, exactly, Fits, target]

end Debit
