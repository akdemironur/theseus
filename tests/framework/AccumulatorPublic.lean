import Theseus.Logic.IndexedRules
import Theseus.Logic.Changes

/-! Client contract for a bounded accumulator. The implementation chooses
    its site description, representation, and mutable blocks. Neither
    method allocates more than its one retired receiver slot. -/
noncomputable section
namespace Accumulator
open Theseus Theseus.Logic Theseus.Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def Bound (n : Int) := 0 ≤ n ∧ n ≤ 10
def next (n : Int) := if n = 10 then n else n + 1
def response (n : Int) := if n = 10 then Value.num 0 else Value.num 1

theorem next_bound {n : Int} (h : Bound n) : Bound (next n) := by
  unfold next
  unfold Bound at *
  split <;> omega

structure View (S : Type) where
  loc : S → Addr
  supports : Memory → S → Prop
  own : GName → S → Int → Assertion
  writes : S → Nat → Prop

variable {S : Type}

def result (V : View S) (γ : GName) (m : Memory) (s : S) (n : Int) (v : Value)
    (allowed : Nat → Prop) : Ensures :=
  fun e out word => iprop(⌜e = .value v ∧ word = [] ∧ Bound n ∧ V.supports out s ∧
    Changes m out 1 allowed⌝ ∗ V.own γ s n)

def Advance (p : Program) (name : String) (V : View S) : Prop :=
  ∀ γ m s n i k vs, V.supports m s → Bound n → Object.Ordinary k →
    m.blocks.size + 1 ≤ 2^31 →
    Rule γ p (.live (.invoke i name [0] :: k) (.ptr (V.loc s) :: vs) m) m (V.own γ s n) k vs
      (result V γ m s (next n) (response n) (fun j => n ≠ 10 ∧ V.writes s j))

def Get (p : Program) (name : String) (V : View S) : Prop :=
  ∀ γ m s n i k vs, V.supports m s → Bound n → Object.Ordinary k →
    m.blocks.size + 1 ≤ 2^31 →
    Rule γ p (.live (.invoke i name [0] :: k) (.ptr (V.loc s) :: vs) m) m (V.own γ s n) k vs
      (result V γ m s n (.num n) (fun _ => False))

structure Spec (p : Program) (advanceName getName : String) (V : View S) : Prop where
  advance : Advance p advanceName V
  get : Get p getName V
end Accumulator
