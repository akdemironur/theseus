import Theseus.Logic.Slice
import Theseus.Logic.Action

/-! Compositional frame inference over Iris assertions. Only explicit laws
    can change the resources. Structural cancellation never uses affine
    weakening. The unused frame is an output of the derivation. -/
namespace Theseus.Framework
open Logic Iris Iris.BI
local bi (IProp CppGF)

def Take (source need frame : Assertion) : Prop := source ⊢ need ∗ frame

namespace Take
variable {P Q R S F G : Assertion} {φ : Prop} {α : Type} {Φ : α → Assertion}

theorem self (P : Assertion) : Take P P iprop(emp) := sep_emp.mpr

theorem nothing (P : Assertion) : Take P iprop(emp) P := emp_sep.mpr

theorem left (h : Take P Q F) (R : Assertion) :
    Take iprop(P ∗ R) Q iprop(F ∗ R) :=
  (sep_mono_left h).trans sep_assoc.mp

theorem right (P : Assertion) (h : Take R Q F) :
    Take iprop(P ∗ R) Q iprop(P ∗ F) :=
  (sep_mono_right h).trans sep_left_comm.mp

theorem first (h : Take P Q iprop(emp)) (R : Assertion) : Take iprop(P ∗ R) Q R :=
  (show P ∗ R ⊢ Q ∗ emp ∗ R from left h R).trans (sep_mono_right emp_sep.mp)

theorem last (P : Assertion) (h : Take R Q iprop(emp)) : Take iprop(P ∗ R) Q P :=
  (show P ∗ R ⊢ Q ∗ P ∗ emp from right P h).trans (sep_mono_right sep_emp.mp)

theorem pair (h : Take P Q F) (k : Take F R G) :
    Take P iprop(Q ∗ R) G :=
  (show P ⊢ Q ∗ F from h).trans ((sep_mono_right k).trans sep_assoc.mpr)

theorem before (law : P ⊢ Q) (h : Take Q R F) : Take P R F := law.trans h

theorem after (h : Take P Q F) (law : Q ⊢ R) : Take P R F :=
  (show P ⊢ Q ∗ F from h).trans (sep_mono_left law)

theorem facts (P : Assertion) (h : φ) : Take P iprop(⌜φ⌝) P :=
  sep_intro_emp_valid_left (pure_intro h) .rfl

theorem witness (x : α) (h : Take P (Φ x) F) : Take P iprop(∃ a, Φ a) F :=
  h.after (exists_intro x)

theorem keep (P : Assertion) [Persistent P] : Take P P P := persistent_sep_dup_mp

theorem use (h : Take P Q F) (k : Q ∗ F ⊢ R) : P ⊢ R :=
  (show P ⊢ Q ∗ F from h).trans k

theorem finish (h : Take P Q iprop(emp)) : P ⊢ Q := h.use sep_emp.mp

theorem focus (h : Take P Q F) (law : Q ⊢ R ∗ S) : Take P R iprop(S ∗ F) :=
  h.use ((sep_mono_left law).trans sep_assoc.mp)

theorem only (h : Take P Q iprop(emp)) (law : Q ⊢ R ∗ S) : Take P R S :=
  h.finish.trans law

theorem replace (h : Take P Q F) (law : Q ⊢ R) (k : R ∗ F ⊢ S) : P ⊢ S :=
  (h.after law).use k

theorem existsLeft (k : ∀ x, Φ x ∗ F ⊢ R) : (∃ x, Φ x) ∗ F ⊢ R :=
  sep_exists_right.mp.trans (exists_elim k)

theorem pureLeft (k : φ → F ⊢ R) : ⌜φ⌝ ∗ F ⊢ R := by
  iintro ⟨%fact,H⟩
  iapply k fact $$ H

theorem restore (x : α) (eq : Φ x = iprop(Q -∗ R))
    (token : Take P iprop(∀ t, Φ t) G) (arg : Take G Q F) : Take P R F :=
  (token.pair arg).after (wand_elim (by rw [← eq]; exact forall_elim x))

theorem repeatable [Persistent Q] (h : Take P Q F) : Take P Q iprop(Q ∗ F) :=
  h.use ((sep_mono_left persistent_sep_dup_mp).trans sep_assoc.mp)

variable {γ : GName} {p : Program} {m out : Memory} {st : State} {k : Code}
  {vs : Stack} {e : Exit} {w : Word} {A B : Ensures}

/-- The inferred frame must reappear on every exit from the indexed rule. -/
theorem rule (step : Indexed.Rule γ p st m Q k vs A)
    (h : Take P Q F) (post : ∀ r t v, iprop(A r t v ∗ F ⊢ B r t v)) :
    Indexed.Rule γ p st m P k vs B :=
  (step.frame F).consequence h post

theorem action (step : Action γ p st m Q k vs e out w S)
    (h : Take P Q F) (post : S ∗ F ⊢ R) :
    Action γ p st m P k vs e out w R :=
  Triple.consequence (step.frame F) h (fun _ _ _ => sep_mono_right post)

end Take
end Theseus.Framework
