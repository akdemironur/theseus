import Theseus.Library.RefArray.Model

/-! A scalar reference projects directly, retaining its original
generation and value across unrelated slot updates. -/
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

theorem int_instances (small : Bool) :
    (if small then Selection.int2 else .int4).template.toTypeName = integers.name := by
  cases small <;> rfl

end Theseus.Library.RefArray
