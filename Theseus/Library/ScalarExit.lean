import Theseus.Library.Dynamic.Storage
import Theseus.Logic.Rules

/-! A scalar automatic object that exits before the next scheduled
destructor. Its complete storage is released without retaining a
secondary array view or a pending cleanup action. -/
namespace Theseus.Library.ScalarExit
open Logic

def SimpleAs (b : Block) (t : Ty) : Prop :=
  (b.storage = .auto ∧ b.whole = none ∧ b.elements = none ∧ b.pending = none ∧ b.fields = []) ∧
  b.ty = some t ∧ b.phase = .live ∧ b.owedAt = none

def Simple (b : Block) := SimpleAs b .int

variable {p : Program} {j : Nat} {b : Block} {m : Memory} {k : Code} {vs : Stack}

theorem destroy_typed {t : Ty} (scalar : Memory.scalarElement t = true)
    (simple : SimpleAs b t) (nz : j ≠ 0)
    (present : m.blocks[j]? = some (some b)) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (Dynamic.released m j)) := by
  obtain ⟨⟨auto,whole,elements,pending,fields⟩,kind,phase,owed⟩ := simple
  have lt := (Array.getElem?_eq_some_iff.mp present).choose
  have retire : Memory.retire m.blocks.size m.blocks j = m.blocks.setIfInBounds j none := by
    cases size : m.blocks.size with
    | zero => omega
    | succ _ => simp [Memory.retire,present,whole,elements,pending,fields]
  refine To.step (u := .live (.destroyMembers (.loc ⟨j,0⟩) :: k) vs m) ?_ ?_ ?_
  · change [autoDestroy p "" (.loc ⟨j,0⟩) k vs m] = _
    simp [autoDestroy,missingReplacement,present,owed,destroyObject,
      show "".isEmpty = true by rfl,Memory.implicitDestruction,Memory.storageAt,nz,
      phase,kind,Bind.bind,Except.bind,Pure.pure,Except.pure]
    cases t <;> first | rfl | cases scalar
  · simp [RollbackTrace.observe,present,show "".isEmpty = true by rfl]
  refine To.step (u := .live (.endObject (.loc ⟨j,0⟩) :: k) vs m) ?_ rfl ?_
  · change [State.live (memberCode (.loc ⟨j,0⟩) m ++ k) vs m] = _
    simp [memberCode,Memory.memberActions,present,elements,fields,Memory.fieldActions]
  refine Segment.one ?_ rfl
  change [State.live k vs (m.finishDestruction (.loc ⟨j,0⟩))] = _
  simp [Memory.finishDestruction,present,auto,Memory.endRecord,Memory.expire,retire,Dynamic.released]

theorem destroy (simple : Simple b) (nz : j ≠ 0)
    (present : m.blocks[j]? = some (some b)) :
    To p (.live (.destroy "" (.loc ⟨j,0⟩) :: k) vs m) (.live k vs (Dynamic.released m j)) :=
  destroy_typed (t := .int) rfl simple nz present

end Theseus.Library.ScalarExit
