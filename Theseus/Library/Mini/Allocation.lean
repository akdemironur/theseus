import Theseus.Library.Mini.Backing
import Theseus.Library.Mini.Storage

/-! Resource rules for the table creation expression in the private constructor
and the release expressions in assignment and destruction. The plan check
precedes the new-expression. The allocator rule applies after that check. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.PointerArray Iris Iris.BI
local bi (IProp CppGF)

def acquired (γ : GName) (m : Memory) (cap : Nat) : Ensures := fun exit out events => iprop(
  ⌜exit = .value (.ptr (addr m)) ∧ events = [] ∧ out = install m (empty trackedTy cap) ∧
    Backing out m.blocks.size [] cap⌝ ∗ storage γ m.blocks.size [] cap)

variable {γ : GName} {m : Memory} {p : Program} {j cap : Nat} {b : Block}

theorem acquire (bound : Eval p (Source.readVar "54:25" "d11") m (.num cap) m)
    (scope : Scoped m) (nz : m.blocks.size ≠ 0) (rt : m.constantFloor = none)
    (room : m.blocks.size < 2^31) (pos : 0 < cap) (legal : cap ≤ limit) :
    Expression γ p Source.newSlots m iprop(emp) (acquired γ m cap) := by
  intro k vs
  refine Rule.lift (exit := .value (.ptr (addr m))) (out := install m (empty trackedTy cap))
    (allocate bound scope nz room legal k vs) ?_
  unfold acquired
  iintro ⟨H,-⟩
  imod storage.issue nz rt pos $$ H with ⟨H,X⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,.live (LiveTable.fresh nz rt pos legal)⟩

theorem LiveTable.release (h : LiveTable m j b [] cap) (rt : m.constantFloor = none)
    (pos arg : String) (ptr : Eval p (Source.load arg Source.data) m (.ptr ⟨j,0⟩) m) :
    Expression γ p (Source.freeSlots pos arg) m (storage γ j [] cap) (freed m j) := by
  rw [storage,ite_eq_right (Nat.ne_of_gt h.positive)]
  have rule := PointerArray.delete_rule (γ := γ) (i := Source.info pos .void)
    (t := trackedTy) (xs := slots [] cap) ptr ⟨rt,b,h.table.allocated.present,h.table.plain⟩
  rw [slots_length h.space] at rule
  exact rule

theorem release_zero (pos arg : String)
    (ptr : Eval p (Source.load arg Source.data) m (.ptr .null) m) :
    Expression γ p (Source.freeSlots pos arg) m (storage γ 0 [] 0)
      (fun exit out events => iprop(⌜exit = .value .unit ∧ out = m ∧ events = []⌝)) :=
  delete_null_rule ptr

end Theseus.Library.Mini
