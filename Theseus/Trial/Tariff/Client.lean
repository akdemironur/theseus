import Theseus.Logic
import Theseus.Trial.Tariff.Program

namespace Theseus.Trial.Tariff
open Logic Iris Iris.BI
local bi (IProp CppGF)

/-- Three per unit plus two extra on each of the first ten. -/
def subtotal (units : Int) : Int := 3 * units + 2 * min units 10

def Spec : Prop :=
  ∀ units : Int, 0 ≤ units → Fits units → Fits (subtotal units + 7) →
    cpp_ref program "bill" [units ↦ subtotal units] returns subtotal units + 7

noncomputable def Credit (γ : GName) (a : Addr) (g : Nat) (n : Int) : Assertion :=
  iprop(⌜0 ≤ n ∧ n ≤ 20⌝ ∗ point γ a g n)

theorem credit_rep (n : Int) (valid : 0 ≤ n ∧ n ≤ 20) : Source.Represents Credit n := by
  intro γ a g
  unfold Credit
  constructor
  · iintro C
    iframe
    ipureintro
    exact valid
  · iintro ⟨-,C⟩
    iexact C

set_option maxHeartbeats 2000000 in
theorem caller (spec : Spec) : VerifiedMain program (· = 72) (fun _ => False) := by
  have total : Fits (subtotal 18 + 7) := by unfold Fits; decide
  have bill := spec 18 (by decide) (by cpp_range) total
  cpp_main
  cpp_local usage
  cpp_local credit
  cpp_use bill framing credit as (credit_rep 9 (by decide))
  cpp_finish

theorem implementation : Spec := by
  intro n nonneg reading total
  cpp_function
  cpp_if h
  · have cost : subtotal n = n * 5 := by
      rw [subtotal, Int.min_eq_left h]
      omega
    rw [cost] at total ⊢
    cpp_store
    · cpp_range
    cpp_return <;> first | rfl | exact total
  · have cost : subtotal n = n * 3 + 20 := by
      rw [subtotal, Int.min_eq_right (by omega)]
      omega
    rw [cost] at total ⊢
    cpp_store
    · cpp_range
    · cpp_range
    cpp_return <;> first | rfl | exact total

theorem verified : VerifiedMain program (· = 72) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun env => caller env.2)

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 72 :=
  verified.only path

end Theseus.Trial.Tariff
