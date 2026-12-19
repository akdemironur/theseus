import Theseus.Library.Unique.Public
import Theseus.Library.Dynamic.Storage

/-! Physical preconditions for adopting a scalar new allocation. A valid
target still needs both spatial permissions before ownership can move. -/
namespace Theseus.Library.Unique
open Logic.Indexed

def Target (m : Memory) : Point → Prop
  | none => True
  | some j => ∃ b, Allocation m j b (.dynamic false) .int 1 ∧ Dynamic.Plain b

variable {m out : Memory} {q : Point} {j : Nat} {x : Int}

theorem Target.transport (h : Target m q)
    (same : ∀ j : Nat, q = some j → j < m.blocks.size → out.blocks[j]? = m.blocks[j]?) :
    Target out q := by
  cases q with
  | none => trivial
  | some j =>
    obtain ⟨b,a,plain⟩ := h
    have lt := (Array.getElem?_eq_some_iff.mp a.present).choose
    exact ⟨b,⟨a.nz,(same j rfl lt).trans a.present,a.storage,a.ty,a.extent⟩,plain⟩

theorem Target.fresh (h : Dynamic.Allocated m out false 1 (some [x])) :
    Target out (some m.blocks.size) := by
  obtain ⟨b,_,a,plain,_⟩ := h.storage
  exact ⟨b,a,plain⟩

theorem Target.bound (h : Target m (some j)) : j < m.blocks.size := by
  obtain ⟨_,a,_⟩ := h
  exact (Array.getElem?_eq_some_iff.mp a.present).choose

end Theseus.Library.Unique
