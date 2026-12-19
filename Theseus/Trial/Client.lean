import Theseus.Logic
import Theseus.Trial.Program

namespace Theseus.Trial
open Logic Iris Iris.BI
local bi (IProp CppGF)

def deviation (n : Int) := if n < 20 then 20 - n else n - 20

theorem distance (n : Int) : deviation n = (n - 20).natAbs := by
  unfold deviation
  split <;> omega

def Spec : Prop :=
  ∀ n : Int, Fits n → Fits (deviation n * 3) →
    cpp_ref program "penalty" [n ↦ deviation n] returns deviation n * 3

noncomputable def BaseFee (γ : GName) (a : Addr) (g : Nat) (n : Int) : Assertion :=
  iprop(⌜0 ≤ n⌝ ∗ point γ a g n)

theorem fee_rep (n : Int) (nonnegative : 0 ≤ n) : Source.Represents BaseFee n := by
  intro γ a g
  unfold BaseFee
  constructor
  · iintro Fee
    iframe
    ipureintro
    exact nonnegative
  · iintro ⟨-,Fee⟩
    iexact Fee

set_option maxHeartbeats 2000000 in
theorem caller (spec : Spec) : VerifiedMain program (· = 27) (fun _ => False) := by
  have price : Fits (deviation 13 * 3) := by unfold Fits; decide
  cpp_main
  cpp_local reading
  cpp_local base
  cpp_use (spec 13 (by cpp_range) price) framing base as (fee_rep 6 (by decide))
  cpp_finish

theorem implementation : Spec := by
  intro n reading price
  cpp_function
  cpp_if h
  · simp only [deviation, ite_eq_left h] at price ⊢
    cpp_store
    · cpp_range
    cpp_return <;> first | rfl | exact price
  · simp only [deviation, ite_eq_right h] at price ⊢
    cpp_store
    · cpp_range
    cpp_return <;> first | rfl | exact price

theorem verified : VerifiedMain program (· = 27) (fun _ => False) :=
  Linked.close (Linked.empty.extend (fun _ => implementation)) (fun env => caller env.2)

theorem only {o : Outcome} (path : OutcomeOf program o) : o = .normal 27 :=
  verified.only path

end Theseus.Trial
