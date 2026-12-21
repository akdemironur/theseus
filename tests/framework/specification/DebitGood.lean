import DebitOne
import Theseus.Framework.SpecCheckBranch

namespace Debit
open Theseus Logic Framework.SpecCheck

cpp_check_spec positive on source against exactly checks (.witness 5 1) :=
  by cpp_spec [paid, exactly, Fits, target]

/-- Extract the strict upper test on the single int reference from the
    actual branch. Any other cast, comparison or operand fails closed. -/
def limit : Option Int :=
  match fn.fn.params, fn.fn.body with
  | [⟨id,.int,true⟩], .block (.branch (.binary _ "<"
      (.cast _ "LValueToRValue" (.var _ arg)) (.lit _ n)) _ _ :: _) =>
    if id == arg then some n else none
  | _, _ => none

theorem selectedLimit : limit = some 4 := rfl
def overdrawn (n : Int) := ∃ cap, limit = some cap ∧ n < cap

set_option maxRecDepth 8192 in
theorem tookElse : source.Took false := sourceTook source false 120 (by decide +kernel)

cpp_check_spec deadBranch on source against funded checks (.unreachable true overdrawn 5 1) := by
  refine ⟨?_,?_,?_,tookElse,paid⟩
  · intro x h
    simp [overdrawn,selectedLimit,funded] at *
    omega
  · cpp_spec [funded, exactly, Fits]
  · simp [overdrawn,selectedLimit]

end Debit
