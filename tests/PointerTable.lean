import Theseus.Library.Dynamic.PointerTable

open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Library.Dynamic
open Theseus.Library.Dynamic.PointerArray

variable {m : Memory}

-- The empty array still has a non-null allocation and an end pointer.
-- None of its cells can be read.
example (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (t : Ty) :
    let out := install m (empty t 0)
    out.offset (.ptr (addr m)) 0 = .ok (.ptr (addr m)) ∧
      out.load (.loc (addr m)) = .error (.ub "out-of-bounds access") ∧
      out.blocks[m.blocks.size]? = some (some (empty t 0)) := by
  have h := Table.fresh nz rt t 0
  exact ⟨h.offset (i := 0) (by simp),h.past,h.allocated.present⟩

-- The overwritten slot's neighbors remain null.
example (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (t : Ty) (x : Addr) :
    let b := empty t 3
    let out := put (install m b) ⟨m.blocks.size,1⟩ b (.ptr x)
    out.load (.loc ⟨m.blocks.size,0⟩) = .ok (.ptr .null) ∧
      out.load (.loc ⟨m.blocks.size,1⟩) = .ok (.ptr x) ∧
      out.load (.loc ⟨m.blocks.size,2⟩) = .ok (.ptr .null) := by
  have h := (Table.fresh nz rt t 3).set (i := 1) (d := .null) rfl x
  exact ⟨(h.slot 0 .null rfl).load (by intro bad; cases bad),
    (h.slot 1 x rfl).load (by intro bad; cases bad),
    (h.slot 2 .null rfl).load (by intro bad; cases bad)⟩

open Iris Iris.BI
local bi (IProp CppGF)

-- Even owning every cell (here an empty region) cannot replace the
-- separate right to release the backing allocation.
example (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none) (t : Ty) :
    ¬ ∀ γ, iprop(heap γ (install m (empty t 0)) ∗ cells γ (addr m) t [] ⊢
      |==> heap γ (released (install m (empty t 0)) m.blocks.size)) :=
  borrow_only nz rt t 0
