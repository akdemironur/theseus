import Theseus.Logic
import Theseus.Library.Reverse.Contract

open Theseus Theseus.Logic Iris Iris.BI
local bi (IProp CppGF)
namespace Theseus.Logic.Indexed

variable {γ : GName} {a : Addr} {g : Nat} {xs ys : List Int}

example : slice γ a g (xs ++ ys) ⊢ slice γ a g (xs ++ ys) :=
  (slice.split xs ys).trans (slice.join xs ys)

example (x y z : Int) :
    slice γ a g [x,y,z] ⊢ integer γ (advance a 1) g y ∗
      ∀ w : Int, integer γ (advance a 1) g w -∗ slice γ a g [x,w,z] :=
  slice.focus (i := 1) (xs := [x,y,z]) rfl

-- Adjacent ranges can share a block. Moving the right endpoint back
-- one element gives two simultaneous claims on the same location.
example (x y z : Int) :
    slice γ a g [x,y] ∗ slice γ (advance a 1) g [z] ⊢ False := by
  refine (slice.disjoint (i := 1) (j := 0) (by simp) (by simp)).trans ?_
  iintro %ne
  exact (ne rfl).elim

private def row : Block :=
  { storage := .auto, ty := some .int, size := 2, fill := .num 8, cells := ∅ }

private def start : Memory := { blocks := #[none, some row] }
private def finish : Memory := { blocks := #[none, none] }

private theorem allocated : Allocation start 1 row .auto .int 2 :=
  ⟨by decide,rfl,rfl,rfl,rfl⟩

private theorem grant : heap γ {} ⊢ |==> (heap γ start ∗ owner γ 1 .auto .int 2 ∗
    slice γ ⟨1,0⟩ 0 [8,8]) := by
  refine fresh_array (m := {}) (out := start) (j := 1) (b := row) (xs := [8,8]) (g := 0) (kind := .auto) rfl allocated ?_ ?_ rfl
  · intro i x h
    have hi : i < 2 := (List.getElem?_eq_some_iff.mp h).choose
    have hx : x = 8 := by
      have mem := List.mem_of_getElem? h
      simpa using mem
    subst x
    exact ⟨by simp,rfl,hi,rfl,rfl,rfl,rfl,trivial,rfl⟩
  · intro k b h
    have lt : k < 1 := (Array.getElem?_eq_some_iff.mp h).choose
    have zero : k = 0 := by omega
    subst k
    change (some none : Option (Option Block)) = _ at h
    cases h

example : heap γ {} ⊢ |==> heap γ finish := by
  have frame : ∀ k : Nat, k ≠ 1 → finish.blocks[k]? = start.blocks[k]? := by
    intro k ne
    by_cases h : k < 2
    · have hz : k = 0 := by omega
      subst k; rfl
    · rw [Array.getElem?_eq_none (by exact Nat.le_of_not_lt h),
          Array.getElem?_eq_none (by exact Nat.le_of_not_lt h)]
  iintro W
  imod grant $$ W with H
  iapply retire_array (xs := [8,8]) allocated rfl frame rfl $$ H

example : start.offset (.ptr ⟨1,0⟩) 2 = .ok (.ptr ⟨1,2⟩) := by
  have r : Range start ⟨1,0⟩ 2 :=
    ⟨by decide,⟨row,rfl,rfl,rfl,Nat.le_refl _⟩,rfl⟩
  exact r.one_past

example : start.load (.loc ⟨1,2⟩) = .error (.ub "out-of-bounds access") :=
  past_end (a := ⟨1,0⟩) (n := 2) (b := row) (by decide) rfl rfl

example : heap γ finish ∗ integer γ ⟨1,1⟩ 0 8 ⊢ False := stale rfl

-- An initialized prefix and a writable, indeterminate tail can coexist.
example (γ : GName) (a : Addr) (g : Nat) (x : Int) :
    region γ a g .int [.num x,.uninit] ⊢
      slice γ a g [x] ∗ region γ (advance a 1) g .int [.uninit] :=
  region.split [.num x] [.uninit]

-- Splitting and rejoining do not mint the missing deallocation authority.
example : ¬ ∀ γ, iprop(heap γ start ∗ slice γ ⟨1,0⟩ 0 [8] ∗
    slice γ ⟨1,1⟩ 0 [8] ⊢ |==> heap γ finish) := by
  intro bad
  apply borrow_cannot_free (m := {}) (out := start) (dead := finish) (j := 1)
    (n := 2) (t := .int) (kind := .auto) (P := fun γ => slice γ ⟨1,0⟩ 0 [8,8])
    (fun _ => grant) rfl
  intro γ
  iintro ⟨W,X⟩
  have split : slice γ ⟨1,0⟩ 0 [8,8] ⊢ slice γ ⟨1,0⟩ 0 [8] ∗ slice γ ⟨1,1⟩ 0 [8] :=
    slice.split [8] [8]
  ihave ⟨L,R⟩ := split $$ X
  iapply bad γ $$ [$W $L $R]

end Theseus.Logic.Indexed
