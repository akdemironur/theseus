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
  unfold world
  iintro ⟨%σ,%models,H⟩
  have empty : σ = ∅ := by
    apply equiv_iff_eq.mp
    intro j
    rw [get?_empty]
    cases eq : PartialMap.get? σ j with
    | none => rfl
    | some val =>
      obtain ⟨g,v⟩ := val
      obtain ⟨cell,h,_⟩ := models _ _ _ eq
      have bound : j < 1 := h.bound
      have ne : j ≠ 0 := h.nz
      omega
  subst σ
  iexact H

private theorem models_empty (m : Memory) : Models m ∅ := by
  intro j g n h
  rw [get?_empty] at h
  contradiction

private theorem pres_self (m : Memory) (a : Addr) : Preserves m m a :=
  fun _ _ _ _ ok => ok

theorem start_one (x : HasInt m a b n) :
    world γ {} ⊢ |==> (world γ m ∗ point γ a b.generation n) := by
  refine start_empty.trans ?_
  iintro H
  imod ghost_map_insert a.block (b.generation,n)
    (get?_empty (M := Map) a.block) $$ H with ⟨H,X⟩
  imodintro
  unfold world point
  isplitl [H]
  · iexists (Iris.Std.insert (∅ : Cells) a.block (b.generation,n))
    iframe; ipureintro
    exact (models_empty m).replace (pres_self _ _) x
  · iframe; ipureintro; exact x.idx

theorem start_two (x : HasInt m a b n) (y : HasInt m d c z) (ne : a.block ≠ d.block) :
    world γ {} ⊢ |==> (world γ m ∗ point γ a b.generation n ∗ point γ d c.generation z) := by
  refine start_empty.trans ?_
  let σ := Iris.Std.insert (∅ : Cells) a.block (b.generation,n)
  have free : PartialMap.get? σ d.block = none := by
    unfold σ
    rw [get?_insert_ne ne, get?_empty]
  iintro H
  imod ghost_map_insert a.block (b.generation,n)
    (get?_empty (M := Map) a.block) $$ H with ⟨H,X⟩
  imod ghost_map_insert d.block (c.generation,z) free $$ H with ⟨H,Y⟩
  imodintro
  unfold world point
  isplitl [H]
  · iexists (Iris.Std.insert σ d.block (c.generation,z))
    iframe; ipureintro
    exact ((models_empty m).replace (pres_self _ _) x).replace (pres_self _ _) y
  · iframe; ipureintro; exact ⟨x.idx,y.idx⟩

end Theseus.Logic
