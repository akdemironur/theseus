import Theseus.Logic
import Theseus.Trial.Dial.Program

namespace Theseus.Trial.Dial
open Theseus.Logic

/-- Advance five positions on a dial marked from 1 to 12. -/
def advance (n : Int) : Int := if n < 8 then n + 5 else n - 7

def Spec (p : Program) : Prop :=
  ∀ n : Int, 1 ≤ n → n ≤ 12 →
    cpp_ref p "rotate" [n ↦ advance n] returns advance n

noncomputable section
open Iris Iris.BI
local bi (IProp CppGF)

def MarkerRep (γ : GName) (a : Addr) (g : Nat) (n : Int) : Assertion :=
  iprop(⌜1 ≤ n ∧ n ≤ 12⌝ ∗ point γ a g n)

theorem pack (n : Int) (lo : 1 ≤ n) (hi : n ≤ 12) :
    Source.Represents MarkerRep n := by
  intro γ a g
  unfold MarkerRep
  constructor
  · iintro H
    iframe
    ipureintro
    exact ⟨lo, hi⟩
  · iintro ⟨-, H⟩
    iexact H

end

set_option maxHeartbeats 3000000 in
theorem caller (spec : Spec program) :
    VerifiedMain program (· = 15) (fun _ => False) := by
  cpp_main
  cpp_local hour
  cpp_local marker
  cpp_use (spec 10 (by decide) (by decide)) framing marker as (pack 4 (by decide) (by decide))
  cpp_use (spec 3 (by decide) (by decide))
  cpp_finish

theorem implementation : Spec program := by
  intro n lo hi
  cpp_function
  cpp_if h
  · cpp_store
    · cpp_range
    cpp_return <;> simp [advance, h]
  · cpp_store
    · cpp_range
    cpp_return <;> simp [advance, h]

theorem verified : VerifiedMain program (· = 15) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun env => caller env.2)

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 15 :=
  verified.only path

end Theseus.Trial.Dial
