import Theseus.Logic.RestoreMain
import Theseus.Logic.GuardSpec

/-! The client depends on the public contract, expression and control
rules and the two lexical continuations. No function bodies are opened. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI RestoreClient
local bi (IProp CppGF)

namespace RestoreClient

/-- Every ordering evaluates the two post-increments on the same
sequence of memories. Evaluating the reference has no store effect. -/
theorem increment_permission (γ : GName) (n : Int) :
    world γ ((caller n).mem 40) ∗ point γ counter 0 n ⊢
      |==> (world γ ((caller (n+1)).mem 40) ∗ point γ counter 0 (n+1)) :=
  write_point (counter_during n) (n+1)

theorem own_arguments (γ : GName) :
    initialWorld γ (initial restore) ⊢
      |==> (world γ ((caller 2).mem 40) ∗ point γ Guard.x 0 40 ∗ point γ counter 0 2) := by
  have first := increment_permission γ 0
  have second := increment_permission γ 1
  rw [show (0 : Int) + 1 = 1 from rfl] at first
  rw [show (1 : Int) + 1 = 2 from rfl] at second
  iintro W
  imod start_locals γ $$ W with ⟨W,X,I⟩
  imod first $$ [$W $I] with ⟨W,I⟩
  imod second $$ [$W $I] with ⟨W,I⟩
  imodintro
  iframe

/-- The guard borrows x. The counter remains framed through both exits. -/
theorem atCall (h : Guard.AttemptSpec) (γ : GName) (φ : Word → Outcome → Prop)
    (onThrow : φ [Guard.event] (.normal 79)) (onReturn : φ [Guard.event] (.normal 83)) :
    AtCall γ φ := by
  intro order args gathered
  have n : Fits 40 := by unfold Fits; decide
  have zero : Fits 0 := by unfold Fits; decide
  have one : Fits 1 := by unfold Fits; decide
  obtain ⟨a,b,orderings,g,ha,hb⟩ : ∃ a b,
      ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧
      gather order args = ([.loc Guard.x,.num a,.num b], []) ∧ Fits a ∧ Fits b := by
    rcases gathered with g | g
    · exact ⟨0,1,.inl ⟨rfl,rfl⟩,g,zero,one⟩
    · exact ⟨1,0,.inr ⟨rfl,rfl⟩,g,one,zero⟩
  have spec := Guard.attempt_cases h γ callInfo order args continuation [] (caller 2) 40 a b
    g handler_available n (by decide) ha hb
  cpp_exits spec with (point γ counter 0 2)
  · intro r out word
    unfold Guard.returnedPost
    iintro ⟨W,⟨%post,X⟩,I⟩
    obtain ⟨lt,rfl,rfl,rfl⟩ := post
    have argsOK : a = 1 ∧ b = 0 := by omega
    obtain ⟨rfl,rfl⟩ := argsOK
    ihave %hx := agreement γ _ Guard.x (caller 2).generation 40 $$ [$W $X]
    ihave %hi := agreement γ _ counter 0 2 $$ [$W $I]
    obtain ⟨_,x_live,_⟩ := hx
    obtain ⟨_,i_live,_⟩ := hi
    iapply finish_return x_live i_live onReturn
  · intro ex out word
    unfold Guard.raisedPost
    iintro ⟨W,⟨%post,X⟩,I⟩
    obtain ⟨lt,rfl,rfl,rfl,exception⟩ := post
    have argsOK : a = 0 ∧ b = 1 := by omega
    obtain ⟨rfl,rfl⟩ := argsOK
    ihave %hx := agreement γ _ Guard.x (caller 2).generation 40 $$ [$W $X]
    ihave %hi := agreement γ _ counter 0 2 $$ [$W $I]
    obtain ⟨_,x_live,_⟩ := hx
    obtain ⟨_,i_live,_⟩ := hi
    iapply finish_catch x_live i_live exception onThrow

theorem verify (h : Guard.AttemptSpec) (φ : Word → Outcome → Prop)
    (onThrow : φ [Guard.event] (.normal 79)) (onReturn : φ [Guard.event] (.normal 83))
    (γ : GName) :
    initialWorld γ (initial restore) ⊢ wp restore (initial restore) [] (purePost φ) :=
  begin_main (own_arguments γ) (atCall h γ φ onThrow onReturn)

end RestoreClient

theorem restore_client (h : Guard.AttemptSpec) :
    VerifiedMain restore (fun z => z = 79 ∨ z = 83) (fun _ => False) :=
  verify h (fun _ o => allowed (fun z => z = 79 ∨ z = 83) (fun _ => False) o)
    (Or.inl rfl) (Or.inr rfl)

theorem restore_entries (h : Guard.AttemptSpec) {w : Word} {o : Outcome}
    (walk : RollbackTrace.Walk restore .all (initial restore) w (.final o)) :
    w = [Guard.event] :=
  observed_post (verify h (fun v _ => v = [Guard.event]) rfl rfl) walk

end Theseus.Logic
