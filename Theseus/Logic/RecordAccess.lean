import Theseus.Memory

/-! Access to a non-base record without array indirection. Construction
allows designation. A method call also requires a live or destroying
receiver. The caller retains its own storage and lifetime invariant. -/
namespace Theseus.Logic

structure RecordAccess (m : Memory) (a : Addr) (b : Block) (cls : String) : Prop where
  element : m.element a = .ok b
  ty : b.ty = some (.record cls)
  active : b.phase = .live ∨ b.phase = .destroying ∨ b.phase = .constructing
  elems : b.elements = none
  derived : b.derivedRoot = none

namespace RecordAccess
variable {m : Memory} {a : Addr} {b : Block} {cls : String}

theorem recordAt (h : RecordAccess m a b cls) : m.recordAt a = .ok (a,b) := by
  rcases h.active with phase|phase|phase <;>
    simp [Memory.recordAt,h.element,phase,h.elems,Bind.bind,Except.bind,Pure.pure,Except.pure] <;>
    exact ⟨rfl,rfl⟩

theorem receiver (h : RecordAccess m a b cls) : m.receiver (.ptr a) = .ok (a,b) := by
  simp [Memory.receiver,Memory.deref,h.element,h.elems,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact h.recordAt

theorem mostDerived (h : RecordAccess m a b cls) : m.mostDerived (.ptr a) = .ok (.loc a) := by
  simp [Memory.mostDerived,h.receiver,h.derived,h.element,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem checkCall (h : RecordAccess m a b cls) (ok : b.phase = .live ∨ b.phase = .destroying) :
    m.checkCall (.loc a) = .ok () := by
  simp only [Memory.checkCall,Memory.receiver,h.recordAt,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rcases ok with phase|phase <;> rw [phase] <;> rfl

theorem recordName (h : RecordAccess m a b cls) : m.recordName (.ptr a) = .ok cls := by
  simp [Memory.recordName,h.receiver,h.ty,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem designate (h : RecordAccess m a b cls) : m.designate (.ptr a) = .ok (.loc a) := by
  simp only [Memory.designate,Memory.deref,h.element,h.elems,h.ty,Bind.bind,Except.bind]
  rcases h.active with phase|phase|phase <;> rw [phase] <;> rfl

end RecordAccess
end Theseus.Logic
