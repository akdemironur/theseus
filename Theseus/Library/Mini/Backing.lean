import Theseus.Library.Mini.Table
import Theseus.Library.Mini.Syntax
import Theseus.Logic.GuardLocal

/-! Applying the backing-storage rules to the precise source expressions. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.PointerArray

variable {m out : Memory} {p : Program} {j i cap : Nat} {b : Block} {x : Item} {xs : List Item}

theorem allocate (bound : Eval p (Source.readVar "54:25" "d11") m (.num cap) m)
    (scope : Scoped m) (nz : m.blocks.size ≠ 0) (room : m.blocks.size < 2^31)
    (legal : cap ≤ limit) :
    Eval p Source.newSlots m (.ptr (addr m)) (install m (empty trackedTy cap)) :=
  PointerArray.allocate (k := 0) rfl bound rfl scope nz room (byte_bounds legal).1

theorem LiveTable.deallocate (h : LiveTable m j b [] cap) (pos arg : String)
    (ptr : Eval p (Source.load arg Source.data) m (.ptr ⟨j,0⟩) m) :
    Eval p (Source.freeSlots pos arg) m .unit (released m j) :=
  PointerArray.delete ptr h.table.allocated h.table.plain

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
