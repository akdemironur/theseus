import Theseus.Library.Dynamic.PointerTable
import Theseus.Library.Mini.Model

/-! Physical slot layout for the header's contiguous array of pointers.
It does not assert that pointed-to objects are live. Access additionally
needs the target's designation proof. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.PointerArray

structure LiveTable (m : Memory) (j : Nat) (b : Block) (xs : List Item) (cap : Nat) : Prop where
  positive : 0 < cap
  legal : cap ≤ limit
  space : xs.length ≤ cap
  table : Table m j trackedTy b (slots xs cap)

inductive Backing (m : Memory) : Nat → List Item → Nat → Prop
  | zero : Backing m 0 [] 0
  | live {j b xs cap} : LiveTable m j b xs cap → Backing m j xs cap

variable {m out : Memory} {p : Program} {j i cap : Nat} {b : Block} {x : Item} {xs : List Item}

theorem LiveTable.fresh (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (pos : 0 < cap) (legal : cap ≤ limit) :
    LiveTable (install m (empty trackedTy cap)) m.blocks.size (empty trackedTy cap) [] cap :=
  ⟨pos,legal,Nat.zero_le _,Table.fresh nz rt trackedTy cap⟩

theorem LiveTable.endpoints (h : LiveTable m j b xs cap) :
    m.offset (.ptr ⟨j,0⟩) cap = .ok (.ptr ⟨j,cap⟩) ∧
    m.load (.loc ⟨j,cap⟩) = .error (.ub "out-of-bounds access") := by
  have step := h.table.offset (Nat.le_refl _)
  have past := h.table.past
  rw [slots_length h.space] at step past
  exact ⟨step,past⟩

theorem LiveTable.push (h : LiveTable m j b xs cap) (space : xs.length < cap) (x : Item) :
    LiveTable (put m ⟨j,xs.length⟩ b (.ptr x.loc)) j
      {b with cells := b.cells.insert xs.length (.ptr x.loc)} (xs ++ [x]) cap := by
  refine ⟨h.positive,h.legal,by simp;omega,?_⟩
  rw [← slots_push space]
  exact h.table.set (slots_spare (Nat.le_refl _) space) _

theorem LiveTable.pop (h : LiveTable m j b (xs ++ [x]) cap) :
    LiveTable (put m ⟨j,xs.length⟩ b (.ptr .null)) j
      {b with cells := b.cells.insert xs.length (.ptr .null)} xs cap := by
  have space : xs.length + 1 ≤ cap := by simpa using h.space
  refine ⟨h.positive,h.legal,Nat.le_of_lt space,?_⟩
  rw [← slots_pop space x]
  exact h.table.set (slots_live (x := x) (by simp) cap) _

theorem Backing.transport (h : Backing m j xs cap) (same : out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Backing out j xs cap := by
  cases h with
  | zero => exact .zero
  | live t => exact .live ⟨t.positive,t.legal,t.space,t.table.transport same rt⟩

theorem Backing.space (h : Backing m j xs cap) : xs.length ≤ cap ∧ cap ≤ limit := by
  cases h with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | live t => exact ⟨t.space,t.legal⟩

end Theseus.Library.Mini
