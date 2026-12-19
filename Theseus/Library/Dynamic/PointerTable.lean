import Theseus.Library.Dynamic.PointerRules
import Theseus.Logic.Subscript

/-! Characterization of all live pointer slots in one backing allocation,
including a null spare tail. A write preserves all other indices.
The end pointer can be formed even for an empty allocation. -/
namespace Theseus.Library.Dynamic.PointerArray
open Logic Logic.Indexed

structure Table (m : Memory) (j : Nat) (t : Ty) (b : Block) (xs : List Addr) : Prop where
  allocated : Allocation m j b (.dynamic true) (.ptr t) xs.length
  plain : Plain b
  slot : ∀ i d, xs[i]? = some d → Slot m ⟨j,i⟩ b 0 (.ptr t) .live (.ptr d)

namespace Table
variable {p : Program} {m out : Memory} {t : Ty} {j i n : Nat} {b : Block}
  {xs : List Addr} {d : Addr} {l r : Expr} {ia ib : Info}

theorem fresh (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (t : Ty) (n : Nat) :
    Table (install m (empty t n)) m.blocks.size t (empty t n) (List.replicate n .null) := by
  refine ⟨by simpa only [List.length_replicate] using allocation (t := t) (n := n) nz,PointerArray.plain t n,?_⟩
  intro i d atIndex
  have lt : i < n := by simpa using (List.getElem?_eq_some_iff.mp atIndex).choose
  rw [List.getElem?_replicate_of_lt lt] at atIndex
  cases Option.some.inj atIndex
  exact PointerArray.slot nz rt lt

theorem transport (h : Table m j t b xs) (same : out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Table out j t b xs :=
  ⟨⟨h.allocated.nz,same.trans h.allocated.present,h.allocated.storage,h.allocated.ty,
    h.allocated.extent⟩,h.plain,fun _ _ atIndex => (h.slot _ _ atIndex).transport same rt⟩

theorem offset (h : Table m j t b xs) (le : i ≤ xs.length) :
    m.offset (.ptr ⟨j,0⟩) i = .ok (.ptr ⟨j,i⟩) := by
  have ne : ((⟨j,0⟩ : Addr) == .null) = false := by
    change (j == 0 && true) = false
    simp [h.allocated.nz]
  simp [Memory.offset,Memory.storageAt,h.allocated.nz,h.allocated.present,h.allocated.extent,ne,
    Bind.bind,Except.bind,Nat.not_lt_of_ge le,show ¬(i : Int) < 0 by omega]
  rfl

theorem past (h : Table m j t b xs) :
    m.load (.loc ⟨j,xs.length⟩) = .error (.ub "out-of-bounds access") := by
  simp [Memory.load,Memory.element,Memory.storageAt,h.allocated.nz,h.allocated.present,h.allocated.extent]

theorem at_index (h : Table m j t b xs) (base : Eval p l m (.ptr ⟨j,0⟩) m)
    (idx : Eval p r m (.num i) m) (atIndex : xs[i]? = some d) :
    Eval p (.binary ia "[]" l r) m (.loc ⟨j,i⟩) m := by
  have cell := h.slot i d atIndex
  simpa only [Nat.zero_add] using eval_index (info := ia) base idx
    (by simpa only [Nat.zero_add] using cell :
     Slot m ⟨j,0+i⟩ b 0 (.ptr t) .live (.ptr d)) h.plain.elements

theorem read (h : Table m j t b xs) (base : Eval p l m (.ptr ⟨j,0⟩) m)
    (idx : Eval p r m (.num i) m) (atIndex : xs[i]? = some d) :
    Eval p (.cast ib "LValueToRValue" (.binary ia "[]" l r)) m (.ptr d) m :=
  eval_read (h.at_index base idx atIndex) (h.slot _ _ atIndex) (by intro bad; cases bad)

theorem set (h : Table m j t b xs) (atIndex : xs[i]? = some d) (next : Addr) :
    Table (put m ⟨j,i⟩ b (.ptr next)) j t {b with cells := b.cells.insert i (.ptr next)}
      (xs.set i next) := by
  have updated := (h.slot _ _ atIndex).after (w := .ptr next) trivial
  refine ⟨⟨h.allocated.nz,updated.present,h.allocated.storage,h.allocated.ty,
    by simp [h.allocated.extent]⟩, h.plain.update _,?_⟩
  intro k w changed
  by_cases eq : i = k
  · subst k
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp atIndex).choose] at changed
    cases Option.some.inj changed
    exact updated
  · rw [List.getElem?_set_ne eq] at changed
    obtain ⟨_,kept⟩ := (h.slot _ _ atIndex).frame (h.slot _ _ changed) (by simp [eq]) (.ptr next)
    cases Option.some.inj (Option.some.inj (updated.present.symm.trans kept.present))
    exact kept

end Table
end Theseus.Library.Dynamic.PointerArray
