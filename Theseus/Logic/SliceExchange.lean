import Theseus.Logic.Slice

/-! Exchange two different cells of a borrowed slice, preserving the
authority for every other ticket, including adjacent borrows. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {m : Memory} {a : Addr} {b : Block}
  {g i j : Nat} {xs : List Int} {x y : Int}

/-- Read at a known block without losing the block identity. -/
theorem slice.atBlock (atIndex : xs[i]? = some x)
    (block : m.blocks[a.block]? = some (some b)) :
    heap γ m ∗ slice γ a g xs ⊢ ⌜Slot m (advance a i) b g .int .live (.num x)⌝ := by
  iintro H
  ihave %found := lookup atIndex $$ H
  obtain ⟨c,h⟩ := found
  cases Option.some.inj (Option.some.inj (h.present.symm.trans block))
  ipureintro
  exact h

def exchange (m : Memory) (a : Addr) (b : Block) (i j : Nat) (x y : Int) : Memory :=
  let first := put m (advance a i) b (.num y)
  put first (advance a j) {b with cells := b.cells.insert (advance a i).index (.num y)} (.num x)

theorem slice.exchange (hx : xs[i]? = some x) (hy : xs[j]? = some y) (ne : i ≠ j)
    (left : Slot m (advance a i) b g .int .live (.num x))
    (right : Slot m (advance a j) b g .int .live (.num y)) :
    heap γ m ∗ slice γ a g xs ⊢ |==>
      (heap γ (Indexed.exchange m a b i j x y) ∗ slice γ a g ((xs.set i y).set j x)) := by
  have diff : advance a i ≠ advance a j := by simp [advance,ne]
  have read : (xs.set i y)[j]? = some y := by simp [ne,hy]
  obtain ⟨c,h⟩ := left.frame right diff (.num y)
  have block := (left.after (w := .num y) trivial).present
  cases Option.some.inj (Option.some.inj (h.present.symm.trans block))
  iintro H
  imod update hx left y $$ H with H
  dsimp only [Indexed.exchange]
  iapply update read h x $$ H

end Theseus.Logic.Indexed
