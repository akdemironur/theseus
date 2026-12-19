import Theseus.Logic.Composition

/-! Opening a cell with the authoritative map gives the checked physical
accesses. Both rules are independent of where the lvalue came from. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

variable {p : Program} {m : Memory} {a : Addr} {g : Nat} {n z : Int}
    {b : Block} {i : Info} {l r : Expr} {γ : GName}

theorem point_access :
    world γ m ∗ point γ a g n ⊢
      ⌜m.load (.loc a) = .ok (.num n) ∧ m.modifiable (.loc a) = .ok ()⌝ := by
  refine (agreement γ m a g n).trans ?_
  iintro %fact
  obtain ⟨_,has,_⟩ := fact
  ipureintro
  exact ⟨has.load,has.modifiable⟩

theorem wrong_generation (slot : m.blocks[a.block]? = some (some b)) (ne : g ≠ b.generation) :
    world γ m ∗ point γ a g n ⊢ False := by
  refine (agreement γ m a g n).trans ?_
  iintro %fact
  obtain ⟨_,has,eq⟩ := fact
  cases Option.some.inj (Option.some.inj (has.present.symm.trans slot))
  exact (ne eq.symm).elim

theorem ExprWP.load (arg : Eval p l m (.loc a) m) :
    ExprWP γ p (.cast i "LValueToRValue" l) m (point γ a g n)
      (fun e out v => iprop(⌜e = .value (.num n) ∧ out = m ∧ v = []⌝ ∗ point γ a g n)) := by
  intro k vs
  apply Triple.inspect (agreement γ m a g n)
  rintro ⟨b,h,rfl⟩
  refine Action.lift (Eval.load arg h k vs) ?_
  exact bupd_intro

theorem ExprWP.assign (rhs : Eval p r m (.num z) m) (lhs : Eval p l m (.loc a) m) :
    ExprWP γ p (.binary i "=" l r) m (point γ a g n)
      (fun e out v => iprop(⌜e = .value (.loc a) ∧
        (∃ b, HasInt m a b n ∧ out = putInt m a b z) ∧ v = []⌝ ∗ point γ a g z)) := by
  intro k vs
  apply Triple.inspect (agreement γ m a g n)
  rintro ⟨b,h,rfl⟩
  refine Triple.lift (m' := putInt m a b z) (e := .value (.loc a)) (Eval.assign rhs lhs h k vs) ?_
  iintro H
  imod write_point h z $$ H with ⟨W,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,⟨b,h,rfl⟩,rfl⟩

theorem write_frame (h : HasInt m a b n) (z : Int) (R : Assertion) :
    world γ m ∗ point γ a b.generation n ∗ R ⊢
      |==> (world γ (putInt m a b z) ∗ point γ a b.generation z ∗ R) := by
  iintro ⟨W,X,F⟩
  imod write_point h z $$ [$W $X] with ⟨W,X⟩
  imodintro
  iframe

end Theseus.Logic
