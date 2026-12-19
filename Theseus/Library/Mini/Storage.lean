import Theseus.Library.Mini.Model
import Theseus.Library.Dynamic.PointerRules

/-! Allocation authority and two complementary regions. Every pointer in
the spare region is live and null. No element ownership is encoded here. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.PointerArray Iris Iris.BI
local bi (IProp CppGF)

def storage (γ : GName) (j : Nat) (xs : List Item) (cap : Nat) : Assertion :=
  if cap = 0 then iprop(emp) else
  iprop(owner γ j (.dynamic true) ptrTy cap ∗ cells γ ⟨j,0⟩ trackedTy (slots xs cap))

def occupied (γ : GName) (j : Nat) (xs : List Item) : Assertion :=
  cells γ ⟨j,0⟩ trackedTy (xs.map Item.loc)

def spare (γ : GName) (j used cap : Nat) : Assertion :=
  cells γ ⟨j,used⟩ trackedTy (List.replicate (cap-used) .null)

namespace storage
variable {γ : GName} {m : Memory} {j cap : Nat} {b : Block} {x : Item} {xs : List Item}

theorem split (pos : 0 < cap) :
    storage γ j xs cap ⊢ owner γ j (.dynamic true) ptrTy cap ∗
      occupied γ j xs ∗ spare γ j xs.length cap := by
  rw [storage,ite_eq_right (Nat.ne_of_gt pos)]
  iintro ⟨O,H⟩
  iframe O
  unfold occupied spare cells
  simp only [slots,List.map_append]
  have separate := region.split (γ := γ)
    (a := ⟨j,0⟩) (g := 0) (t := .ptr trackedTy) ((xs.map Item.loc).map Value.ptr)
    ((List.replicate (cap-xs.length) Addr.null).map Value.ptr)
  simp only [List.length_map,advance,Nat.zero_add] at separate
  iapply separate $$ H

theorem join (pos : 0 < cap) :
    owner γ j (.dynamic true) ptrTy cap ∗ occupied γ j xs ∗ spare γ j xs.length cap ⊢
      storage γ j xs cap := by
  rw [storage,ite_eq_right (Nat.ne_of_gt pos)]
  unfold occupied spare cells
  simp only [slots,List.map_append]
  iintro ⟨O,H⟩
  iframe O
  have combine := region.join (γ := γ) (a := ⟨j,0⟩) (g := 0) (t := .ptr trackedTy)
    ((xs.map Item.loc).map Value.ptr) ((List.replicate (cap-xs.length) Addr.null).map Value.ptr)
  simp only [List.length_map,advance,Nat.zero_add] at combine
  iapply combine $$ H

theorem issue (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (pos : 0 < cap) :
    heap γ m ⊢ |==> (heap γ (install m (empty trackedTy cap)) ∗
      storage γ m.blocks.size [] cap) := by
  rw [storage,ite_eq_right (Nat.ne_of_gt pos)]
  exact PointerArray.issue nz rt _ _

theorem push (space : xs.length < cap) (old : Slot m ⟨j,xs.length⟩ b 0 ptrTy .live (.ptr .null))
    (x : Item) : heap γ m ∗ storage γ j xs cap ⊢
      |==> (heap γ (put m ⟨j,xs.length⟩ b (.ptr x.loc)) ∗ storage γ j (xs ++ [x]) cap) := by
  simp only [storage,ite_eq_right (show cap ≠ 0 by omega),← slots_push space]
  have step := PointerArray.update (γ := γ) (a := ⟨j,0⟩) (t := trackedTy) (b := b) (m := m)
    (slots_spare (Nat.le_refl _) space) (by simpa only [advance,Nat.zero_add,ptrTy] using old) x.loc
  simp only [advance,Nat.zero_add] at step
  iintro ⟨H,O,X⟩
  imod step $$ [$H $X] with ⟨H,X⟩
  imodintro
  iframe

theorem pop (space : xs.length < cap) (old : Slot m ⟨j,xs.length⟩ b 0 ptrTy .live (.ptr x.loc)) :
    heap γ m ∗ storage γ j (xs ++ [x]) cap ⊢
      |==> (heap γ (put m ⟨j,xs.length⟩ b (.ptr .null)) ∗ storage γ j xs cap) := by
  simp only [storage,ite_eq_right (show cap ≠ 0 by omega)]
  rw [← slots_pop space x]
  have step := PointerArray.update (γ := γ) (a := ⟨j,0⟩) (t := trackedTy) (b := b) (m := m)
    (slots_live (i := xs.length) (xs := xs ++ [x]) (x := x) (by simp) cap)
    (by simpa only [advance,Nat.zero_add,ptrTy] using old) .null
  simp only [advance,Nat.zero_add] at step
  iintro ⟨H,O,X⟩
  imod step $$ [$H $X] with ⟨H,X⟩
  imodintro
  iframe

end storage
end Theseus.Library.Mini
