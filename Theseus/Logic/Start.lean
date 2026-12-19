import Theseus.Logic.Specs

/-! Issuing permissions for the first initialized locals. The empty
initial heap has no issued tokens. The caller can wait until the call
boundary to issue tokens for the cells it will pass and frame. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI Iris.Std Iris.Std.LawfulPartialMap
local bi (IProp CppGF)

variable {γ : GName} {m : Memory} {a d : Addr} {b c : Block} {n z : Int}

theorem start_empty : world γ {} ⊢ (γ ↪●MAP (∅ : Cells)) := by
  unfold world inventory
  iintro ⟨%σ,%models,H⟩
  have empty : σ = ∅ := by
    apply equiv_iff_eq.mp
    intro j
    rw [get?_empty]
    cases eq : PartialMap.get? σ j with
    | none => rfl
    | some val =>
      obtain ⟨a,_,_,h,_,_⟩ := models _ _ eq
      have bound : a.block < 1 := h.bound
      have ne := h.nz
      omega
  subst σ
  iexact H

private theorem start (P : Facts) : world γ {} ⊢ inventory γ P := by
  refine start_empty.trans ?_
  unfold inventory
  iintro H
  iexists (∅ : Cells)
  iframe; ipureintro
  intro j x h
  rw [get?_empty] at h
  contradiction

theorem start_one (x : HasInt m a b n) :
    world γ {} ⊢ |==> (world γ m ∗ point γ a b.generation n) := by
  apply fresh_point x _ (fun _ _ _ _ h => by have := h.bound; have := h.nz; simp at *; omega)
  change (#[none] : Array (Option Block))[a.block]? = none
  exact Array.getElem?_eq_none (by have := x.nz; simp; omega)

theorem start_two (x : HasInt m a b n) (y : HasInt m d c z) (ne : a.block ≠ d.block) :
    world γ {} ⊢ |==> (world γ m ∗ point γ a b.generation n ∗ point γ d c.generation z) := by
  let P : Facts := fun k e => k ≠ cellKey d ∧ Models m k e
  let empty : Facts := fun _ _ => False
  have first : P (cellKey a) (intEntry b.generation n) :=
    ⟨fun h => ne (congrArg Prod.fst h),a,b,n,x,rfl,rfl⟩
  have second : Models m (cellKey d) (intEntry c.generation z) := ⟨d,c,z,y,rfl,rfl⟩
  refine (start empty).trans ?_
  unfold world point
  iintro W
  imod inventory.issue (P := empty) (fun _ h => h) (fun _ _ _ h => h.elim) first
    $$ W with ⟨W,X⟩
  imod inventory.issue (P := P) (fun _ h => h.1 rfl) (fun _ _ _ h => h.2) second
    $$ W with ⟨W,Y⟩
  imodintro
  iframe; ipureintro
  exact ⟨x.idx,y.idx⟩

end Theseus.Logic
