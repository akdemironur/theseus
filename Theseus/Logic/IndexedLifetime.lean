import Theseus.Logic.Indexed
import Theseus.Replacement

/-! Transfer cell tickets across physical changes to a complete automatic
integer. The allocation key survives the gap. The storage address survives
reuse, but the old lifetime ticket cannot be used with the new heap. -/
noncomputable section
namespace Theseus.Logic.Indexed
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {a : Addr} {b c : Block} {m mid out : Memory}
  {id : String} {g : Nat} {ph : Phase} {v : Value}

theorem Valid.present {k : Key} {e : Entry} (h : Valid m k e) :
    ∃ b, m.blocks[k.1]? = some (some b) := by
  cases h with
  | element s => exact ⟨_,s.present⟩
  | allocation s => exact ⟨_,s.present⟩

theorem Valid.transport {k : Key} {e : Entry} (h : Valid m k e)
    (same : out.blocks[k.1]? = m.blocks[k.1]?) (runtime : out.constantFloor = none) :
    Valid out k e := by
  cases h with
  | element s => exact .element (s.transport same runtime)
  | allocation s => exact .allocation {s with present := same.trans s.present}

theorem heap.transport (pres : ∀ (j : Nat) b, m.blocks[j]? = some (some b) →
    out.blocks[j]? = some (some b)) (runtime : out.constantFloor = none) :
    heap γ m ⊢ heap γ out := by
  apply inventory.map
  intro k e h
  obtain ⟨b,hb⟩ := h.present
  exact h.transport ((pres _ b hb).trans hb.symm) runtime

/-- While a complete scalar is changing phase there are no sibling
elements. Storage ownership and all other blocks still have to be framed. -/
theorem preserve_slot (old : Memory.IntSlot m id a b) (next : Memory.IntSlot out id a c)
    (frame : Memory.SlotFrame m out a) :
    ExceptKey (cellKey a) (Valid m) (Valid out) := by
  intro k e ne h
  by_cases same : k.1 = a.block
  · cases h with
    | @element d y _ _ _ _ s =>
      change d.block = a.block at same
      have present := s.present
      rw [same,old.block] at present
      cases Option.some.inj (Option.some.inj present)
      have lt := s.bound
      rw [old.size] at lt
      exact (ne (by simp [cellKey,same,old.start,show d.index = 0 by omega])).elim
    | @allocation j y _ _ _ s =>
      change j = a.block at same
      subst j
      cases Option.some.inj (Option.some.inj (old.block.symm.trans s.present))
      exact .allocation (b := c) ⟨next.nonnull,next.block,
        next.kind.trans (old.kind.symm.trans s.storage),
        next.type.trans (old.type.symm.trans s.ty),
        next.size.trans (old.size.symm.trans s.extent)⟩
  · apply h.transport (frame.other _ same)
    simpa [Memory.inConstant] using next.runtime

theorem transition {action : Memory.ScalarAction}
    (change : m.changeScalar id action = .ok (mid,a)) (old : Memory.IntSlot m id a b) :
    heap γ m ∗ cell γ a g .int ph v ⊢ |==>
      (heap γ mid ∗ cell γ a (if action = .reuse then b.generation + 1 else b.generation)
        .int (if action = .reuse then .reserved else .ended) .uninit) := by
  obtain ⟨y,z,before,after,frame,state,gen,empty,fill⟩ := Memory.changeScalar_spec change
  cases Option.some.inj (Option.some.inj (old.block.symm.trans before.block))
  apply inventory.update (preserve_slot old after frame)
  apply Valid.element (b := z) (a := a)
  exact ⟨after.nonnull,after.block,by rw [after.start,after.size]; decide,after.type,gen,
    by rw [Memory.cellPhase,after.scalar]; exact state,by simp [empty,fill],
    rfl,by simpa [Memory.inConstant] using after.runtime⟩

theorem init_slot (slot : Memory.IntSlot mid id a b) (reserved : b.phase = .reserved)
    (typed : Shape .int v) :
    ∃ out, mid.initScalar a v = .ok out ∧
      (heap γ mid ∗ cell γ a b.generation .int .reserved .uninit ⊢ |==>
        (heap γ out ∗ cell γ a b.generation .int .live v)) := by
  obtain ⟨out,init,stored⟩ := Memory.initScalar_ready slot.block slot.nonnull slot.start
    slot.size slot.scalar reserved v
  obtain ⟨_,_,scopes,size,_,_,_,other⟩ := Memory.initScalar_effect init
  have frame : Memory.SlotFrame mid out a := ⟨scopes,size,other⟩
  let next := {b with phase := .live, cells := b.cells.insert 0 v}
  have after : Memory.IntSlot out id a next :=
    ⟨by simpa [Memory.inConstant,Memory.constantFloor,scopes] using slot.runtime,
      (frame.lookup id).trans slot.name,slot.nonnull,slot.start,stored,slot.owner,
      slot.kind,slot.whole,slot.scalar,slot.direct,slot.size,slot.type⟩
  refine ⟨out,init,inventory.update (preserve_slot slot after frame) ?_⟩
  apply Valid.element (b := next) (a := a)
  exact ⟨slot.nonnull,stored,by rw [slot.start,after.size]; decide,after.type,rfl,
    by simp [Memory.cellPhase,next,slot.scalar],by simp [next,slot.start],typed,
    by simpa [Memory.inConstant] using after.runtime⟩

/-- For a complete live local the machine can reserve storage and
initialize either a new value or a live indeterminate int. -/
theorem replace (old : Memory.IntSlot m id a b) (live : b.phase = .live)
    {w : Value} (typed : Shape .int w) :
    ∃ mid out, m.changeScalar id .reuse = .ok (mid,a) ∧ mid.initScalar a w = .ok out ∧
      (heap γ m ∗ cell γ a b.generation .int .live v ⊢ |==>
        (heap γ out ∗ cell γ a (b.generation + 1) .int .live w)) ∧
      (heap γ out ∗ cell γ a b.generation .int .live v ⊢ False) := by
  have reserve := Memory.scalarTransition_iff.mp (.reuse old (.inl live))
  obtain ⟨y,z,before,after,_,state,gen,_⟩ := Memory.changeScalar_spec reserve
  cases Option.some.inj (Option.some.inj (old.block.symm.trans before.block))
  simp only [↓reduceIte] at state gen
  obtain ⟨out,init,ready⟩ := init_slot (γ := γ) after state typed
  rw [gen] at ready
  refine ⟨_,out,reserve,init,?_,?_⟩
  · iintro H
    have step := transition (γ := γ) (g := b.generation) (ph := .live) (v := v) reserve old
    simp only [↓reduceIte] at step
    imod step $$ H with H
    iapply ready $$ H
  · obtain ⟨out',done,stored⟩ := Memory.initScalar_ready after.block after.nonnull
      after.start after.size after.scalar state w
    rw [init] at done
    cases done
    exact wrong_generation stored (by simp [gen])

end Theseus.Logic.Indexed
