import Theseus.Logic.Changes

/-! Exchange on a region of arbitrary typed scalar slots. The two
addresses must differ, but the two stored values (including pointers)
may coincide. Both writes preserve the allocation and other slots. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {m : Memory} {a d : Addr} {b : Block} {g i j : Nat}
  {t : Ty} {xs : List Value} {x y : Value}

theorem Slot.same_block (left : Slot m a b g t .live x) (right : Slot m d b g t .live y)
    (same : d.block = a.block) (ne : a ≠ d) : Slot (put m a b y) d {b with cells := b.cells.insert a.index y} g t .live y := by
  obtain ⟨c,h⟩ := left.frame right ne y
  have block := (left.after right.shape).present
  have present := h.present
  rw [same] at present
  cases Option.some.inj (Option.some.inj (present.symm.trans block))
  exact h

namespace region

theorem update (atIndex : xs[i]? = some x)
    (slot : Slot m (advance a i) b g t .live x) (typed : Shape t y) :
    heap γ m ∗ region γ a g t xs ⊢ |==>
      (heap γ (put m (advance a i) b y) ∗ region γ a g t (xs.set i y)) := by
  iintro ⟨W,H⟩
  ihave ⟨X,K⟩ := focus atIndex $$ H
  imod write slot typed $$ [$W $X] with ⟨W,X⟩
  imodintro
  iframe W
  iapply K $$ %y X

def swapped (m : Memory) (a d : Addr) (b : Block) (x y : Value) : Memory :=
  put (put m a b y) d {b with cells := b.cells.insert a.index y} x

theorem changes {W : Nat → Prop} (left : Slot m a b g t .live x)
    (right : Slot m d b g t .live y) (same : d.block = a.block) (ne : a ≠ d)
    (allow : W a.block) : Changes m (swapped m a d b x y) 0 W :=
  (Changes.write left y allow).trans
    (Changes.write (left.same_block right same ne) x (same.symm ▸ allow))

theorem exchange (hx : xs[i]? = some x) (hy : xs[j]? = some y) (ne : i ≠ j)
    (left : Slot m (advance a i) b g t .live x)
    (right : Slot m (advance a j) b g t .live y) :
    heap γ m ∗ region γ a g t xs ⊢ |==>
      (heap γ (swapped m (advance a i) (advance a j) b x y) ∗
        region γ a g t ((xs.set i y).set j x)) := by
  have diff : advance a i ≠ advance a j := by simp [advance,ne]
  have read : (xs.set i y)[j]? = some y := by simp [ne,hy]
  iintro H
  imod update hx left right.shape $$ H with H
  dsimp only [swapped]
  iapply update read (left.same_block right rfl diff) left.shape $$ H

end region
end Theseus.Logic.Indexed
