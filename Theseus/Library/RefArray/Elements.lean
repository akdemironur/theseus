import Theseus.Library.RefArray.Model
import Theseus.Library.Mini.TrackedCount
import Theseus.Library.Mini.Contract

/-! The two element dictionaries. A scalar reference projects directly.
A reference to a nontrivial Tracked object projects through its value
member and preserves the destructor's link to the growth plan. -/
namespace Theseus.Library.RefArray
open Logic Logic.Indexed

structure Number where
  loc : Addr
  generation : Nat
  value : Int

def Number.live (m : Memory) (x : Number) : Prop :=
  ∃ b, Slot m x.loc b x.generation .int .live (.num x.value) ∧
    b.phase = .live ∧ b.arraySite = none ∧ b.elements = none

theorem Number.project {m : Memory} {x : Number} (h : live m x) :
    Projection m x.loc none x.value := by
  obtain ⟨b,slot,phase,site,elems⟩ := h
  refine ⟨?_,?_,slot.load (by intro eq; cases eq)⟩
  · simp [Memory.address,slot.element,site,Bind.bind,Except.bind,Pure.pure,Except.pure]
  · simp only [Memory.designate,Memory.deref,slot.element,phase,elems,Bind.bind,Except.bind]
    rfl

def integers : Element Number where
  name := number
  loc := Number.loc
  value := Number.value
  via := none
  footprint x j := j = x.loc.block
  live := Number.live
  project := Number.project
  preserve := by
    rintro m out x ⟨b,slot,rest⟩ same rt
    exact ⟨_,slot.transport (same _ rfl (Array.getElem?_eq_some_iff.mp slot.present).choose) rt,rest⟩

variable {q : Mini.Plan} {x : Mini.Item} {m out : Memory}

structure Active (q : Mini.Plan) (m : Memory) (x : Mini.Item) : Prop where
  members : Mini.Tracked.Members m q x
  phase : ∀ b, m.blocks[x.root]? = some (some b) → b.phase = .live

theorem Active.project (h : Active q m x) :
    Projection m x.loc (some Mini.valueId) x.value := by
  obtain ⟨b,direct,fields⟩ := h.members.root
  refine ⟨direct.address,direct.designate,x.payload,?_,
    h.members.payload.load (by intro eq; cases eq)⟩
  apply direct.member (f := ⟨"d5",false,some x.payload,0⟩) _ rfl
  rw [fields]
  rfl

theorem Active.preserve (h : Active q m x)
    (keep : ∀ j, x.owns j → j < m.blocks.size → out.blocks[j]? = m.blocks[j]?)
    (rt : out.constantFloor = none) : Active q out x := by
  refine ⟨h.members.transport keep rt,?_⟩
  obtain ⟨b,direct,_⟩ := h.members.root
  intro c present
  have same := keep x.root (by simp [Mini.Item.owns])
    (Array.getElem?_eq_some_iff.mp direct.present).choose
  exact h.phase c (same.symm.trans present)

def objectsOf (q : Mini.Plan) : Element Mini.Item where
  name := tracked
  loc := Mini.Item.loc
  value := Mini.Item.value
  via := some Mini.valueId
  footprint := Mini.Item.owns
  live := Active q
  project := Active.project
  preserve := Active.preserve

theorem int_instances (small : Bool) :
    (if small then Selection.int2 else .int4).template.toTypeName = integers.name := by
  cases small <;> rfl

theorem tracked_instances (q : Mini.Plan) (small : Bool) :
    (if small then Selection.tracked2 else .tracked4).template.toTypeName = (objectsOf q).name := by
  cases small <;> rfl

end Theseus.Library.RefArray
