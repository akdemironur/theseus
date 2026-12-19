import Theseus.Logic.Hoare

/-! A specialization of Triple for a known exit. The parameters may be
symbolic, including the exit and word. A proof may still branch internally.
The bind rule joins at a live machine state with the same physical store
in both the resumed state and the next world interpretation. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

def Action (γ : GName) (p : Program) (s : State) (m : Memory)
    (P : Assertion) (k : Code) (vs : Stack) (e : Exit) (out : Memory) (v : Word)
    (Q : Assertion) : Prop :=
  Triple γ p s m P k vs (fun r t w => iprop(⌜r = e ∧ t = out ∧ w = v⌝ ∗ Q))

namespace Action

variable {γ : GName} {p : Program} {s : State} {m mid out : Memory}
  {P Q R : Assertion} {k k' : Code} {vs vs' : Stack} {e e' : Exit} {w u v : Word} {Φ : Post}

theorem lift (path : Segment p s (resume k vs e out) v)
    (resources : world γ m ∗ P ⊢ |==> (world γ out ∗ Q)) :
    Action γ p s m P k vs e out v Q := by
  refine Triple.lift (e := e) (m' := out) path ?_
  iintro H
  imod resources $$ H with ⟨W,H⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem frame (a : Action γ p s m P k vs e out v Q) (F : Assertion) :
    Action γ p s m iprop(P ∗ F) k vs e out v iprop(Q ∗ F) := by
  refine Triple.consequence (Triple.frame a F) .rfl ?_
  intro r t word
  iintro ⟨⟨%ok,H⟩,F⟩
  iframe
  ipureintro
  exact ok

theorem use (a : Action γ p s m P k vs e out v Q)
    (next : world γ out ∗ Q ⊢ wp p (resume k vs e out) (w ++ v) Φ) :
    world γ m ∗ P ⊢ wp p s w Φ := by
  apply Triple.use a
  intro r t word
  iintro ⟨W,%ok,H⟩
  obtain ⟨rfl,rfl,rfl⟩ := ok
  iapply next $$ [$W $H]

theorem bind (a : Action γ p s m P k vs e mid u Q)
    (b : Action γ p (resume k vs e mid) mid Q k' vs' e' out v R) :
    Action γ p s m P k' vs' e' out (u ++ v) R := by
  intro hist post
  let K := cont γ p k' vs' (fun r t w => iprop(⌜r = e' ∧ t = out ∧ w = u ++ v⌝ ∗ R)) hist post
  apply (a.frame K).use
  apply (b.frame K).use
  unfold K cont
  iintro ⟨W,H,C⟩
  rw [List.append_assoc]
  iapply C $$ %e' %out %(u ++ v) W
  dsimp only
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl⟩

theorem consequence {S : Ensures}
    (a : Action γ p s m P k vs e out v Q) (post : Q ⊢ S e out v) :
    Triple γ p s m P k vs S := by
  apply Triple.consequence a .rfl
  intro r t word
  iintro ⟨%ok,H⟩
  obtain ⟨rfl,rfl,rfl⟩ := ok
  iapply post $$ H

end Action
end Theseus.Logic
