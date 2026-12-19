import Theseus.Logic.Exits
import Theseus.Logic.GuardModel

/-! The contract of the translated attempt function at its supported caller layout. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

namespace Guard

def attemptPost (γ : GName) (c : Caller) (n a b : Int) : Ensures :=
  fun e out v => iprop(
    ⌜v = [event] ∧
      (if a < b then e = .raised ex ∧ out = thrown c n ∧ out.load ex.loc = .ok (.num (n+1))
       else e = .value (.num (n+1)) ∧ out = normal c n)⌝ ∗ point γ x c.generation n)

def AttemptSpec : Prop :=
  ∀ γ i order args k vs (c : Caller) n a b,
    gather order args = ([.loc x,.num a,.num b],vs) →
    escapesCleanup ex k = false → Fits n → n < 2147483647 → Fits a → Fits b →
    Call γ restore i fn order args (c.mem n) (point γ x c.generation n) k vs
      (attemptPost γ c n a b)

def returnedPost (γ : GName) (c : Caller) (n a b : Int)
    (r : Value) (out : Memory) (v : Word) := iprop(
  ⌜¬ a < b ∧ r = .num (n+1) ∧ out = normal c n ∧ v = [event]⌝ ∗ point γ x c.generation n)

def raisedPost (γ : GName) (c : Caller) (n a b : Int)
    (exception : ExceptionObject) (out : Memory) (v : Word) := iprop(
  ⌜a < b ∧ exception = ex ∧ out = thrown c n ∧ v = [event] ∧
    out.load ex.loc = .ok (.num (n+1))⌝ ∗ point γ x c.generation n)

/-- Split the conditional postcondition into the two exits of a call.
The catch-side proof receives the live exception and the original cell. -/
theorem attempt_cases (h : AttemptSpec) (γ : GName) (i : Info) (order : List Nat)
    (args : Stack) (k : Code) (vs : Stack) (c : Caller) (n a b : Int)
    (actual : gather order args = ([.loc x,.num a,.num b],vs))
    (safe : escapesCleanup ex k = false) (fit : Fits n) (room : n < 2147483647)
    (ha : Fits a) (hb : Fits b) :
    Call γ restore i fn order args (c.mem n) (point γ x c.generation n) k vs
      (exits (returnedPost γ c n a b) (raisedPost γ c n a b)) := by
  refine Triple.consequence (h γ i order args k vs c n a b actual safe fit room ha hb) .rfl ?_
  intro e out v
  unfold attemptPost
  iintro ⟨%post,X⟩
  obtain ⟨rfl,post⟩ := post
  by_cases lt : a < b
  · rw [ite_eq_left lt] at post
    obtain ⟨rfl,rfl,load⟩ := post
    simp only [exits,raisedPost]
    iframe
    ipureintro
    exact ⟨lt,trivial,trivial,trivial,load⟩
  · rw [ite_eq_right lt] at post
    obtain ⟨rfl,rfl⟩ := post
    simp only [exits,returnedPost]
    iframe
    ipureintro
    exact ⟨lt,trivial,trivial,trivial⟩

end Guard

end Theseus.Logic
