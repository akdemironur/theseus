import Theseus.Library.Dynamic.PointerTable
import Theseus.Library.Mini.Model
import Theseus.Library.Mini.Syntax
import Theseus.Logic.GuardLocal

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

theorem allocate (bound : Eval p (Source.readVar "54:25" "d11") m (.num cap) m)
    (scope : Scoped m) (nz : m.blocks.size ≠ 0) (room : m.blocks.size < 2^31)
    (legal : cap ≤ limit) :
    Eval p Source.newSlots m (.ptr (addr m)) (install m (empty trackedTy cap)) :=
  PointerArray.allocate (k := 0) rfl bound rfl scope nz room (byte_bounds legal).1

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

theorem LiveTable.deallocate (h : LiveTable m j b [] cap) (pos arg : String)
    (ptr : Eval p (Source.load arg Source.data) m (.ptr ⟨j,0⟩) m) :
    Eval p (Source.freeSlots pos arg) m .unit (released m j) :=
  PointerArray.delete ptr h.table.allocated h.table.plain

theorem Backing.transport (h : Backing m j xs cap) (same : out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Backing out j xs cap := by
  cases h with
  | zero => exact .zero
  | live t => exact .live ⟨t.positive,t.legal,t.space,t.table.transport same rt⟩

theorem Backing.space (h : Backing m j xs cap) : xs.length ≤ cap ∧ cap ≤ limit := by
  cases h with
  | zero => exact ⟨Nat.le_refl _,Nat.zero_le _⟩
  | live t => exact ⟨t.space,t.legal⟩

theorem Backing.at_result (h : Backing m j xs cap) (atIndex : xs[i]? = some x)
    (base : Eval p (Source.load "106:53" Source.data) m (.ptr ⟨j,0⟩) m)
    (idx : Eval p (Source.readVar "106:58" "d25") m (.num i) m)
    (active : m.designate (.ptr x.loc) = .ok (.loc x.loc)) :
    Eval p Source.atResult m (.loc x.loc) m := by
  cases h with
  | zero => simp at atIndex
  | live t =>
    have read := t.table.read (ia := Source.info "106:53" ptrTy .lvalue)
      (ib := Source.info "106:53" ptrTy) base idx (slots_live atIndex _)
    exact Eval.cast (Eval.dereference read active) (by decide) rfl

end Theseus.Library.Mini
