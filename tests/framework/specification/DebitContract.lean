import Theseus.Framework.SpecCheckMode

/-! Fixed independent intent, resources and contracts for all four runs.
    This file imports no application or execution witness. -/
namespace Debit
open Theseus Logic Framework.SpecCheck

def target (n : Int) := max 0 (n - 4)

/-- The input is a nonnegative signed credit in a writable local. The
    caller reserves a credit and a result after the null slot. The returned amount must fit as well. -/
def exactly : Contract Int Int where
  intended n := 0 ≤ n
  resources n := Fits n ∧ (1 : Nat) + 2 ≤ 2^31
  pre n := 0 ≤ n
  feasible n y := Fits y ∧ 0 ≤ y ∧ y ≤ n
  post n y := y = target n
  observe n y := y = max 0 (n - 4)

def impossible := { exactly with pre := fun n => 4 ≤ n ∧ n < 4 }
def clipped := { exactly with pre := fun n => n ≥ 6 }
def funded := { exactly with pre := fun n => n ≥ 4 }
def weak := { exactly with post := fun n y => 0 ≤ y ∧ y ≤ n }
def cheaper := { exactly with post := fun n y => y = max 0 (n - 3) }

theorem five : exactly.Legal 5 := by
  simp [Contract.Legal,exactly,Fits]

theorem expectsOne : exactly.observe 5 1 := rfl

end Debit
