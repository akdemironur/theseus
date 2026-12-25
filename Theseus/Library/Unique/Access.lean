import Theseus.Logic.RecordAccess
import Theseus.Library.Method
import Theseus.Library.Unique.Syntax
import Theseus.Library.Unique.Layout
import Theseus.Logic.GuardLocal

/-! The same pointer projection is legal in an ordinary method and in the
body of a destructor. The receiver's lookup and the field's lifetime
are required for both. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {s : Site} {q r : Point} {arg : Method.Arg}

def pointAddr : Point → Addr
  | none => .null
  | some j => ⟨j,0⟩

theorem point_ptr (q : Point) : ptr q = .ptr (pointAddr q) := by cases q <;> rfl

/-- The object's active root may be live or under destruction. -/
structure Active (m : Memory) (s : Site) (phase : Phase) : Prop where
  inLife : phase = .live ∨ phase = .destroying
  element : m.element s.loc = .ok {s.header with phase}

variable {phase : Phase}

theorem Layout.active (l : Layout m s) : Active m s .live := ⟨.inl rfl,l.element⟩

theorem Layout.address (l : Layout m s) : m.address (.loc s.loc) = .ok (.ptr s.loc) := by
  simp [Memory.address,l.element,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]

namespace Active

private theorem access (l : Active m s phase) : RecordAccess m s.loc {s.header with phase} cls :=
  ⟨l.element,rfl,l.inLife.imp_right Or.inl,rfl,rfl⟩

theorem recordAt (l : Active m s phase) :
    m.recordAt s.loc = .ok (s.loc,{s.header with phase}) := l.access.recordAt

theorem receiver (l : Active m s phase) :
    m.receiver (.ptr s.loc) = .ok (s.loc,{s.header with phase}) := l.access.receiver

theorem recordName (l : Active m s phase) : m.recordName (.ptr s.loc) = .ok cls := l.access.recordName

theorem mostDerived (l : Active m s phase) : m.mostDerived (.ptr s.loc) = .ok (.loc s.loc) :=
  l.access.mostDerived

theorem checkCall (l : Active m s phase) : m.checkCall (.loc s.loc) = .ok () := l.access.checkCall l.inLife

theorem designate (l : Active m s phase) : m.designate (.ptr s.loc) = .ok (.loc s.loc) := l.access.designate

theorem member (l : Active m s phase) : m.member (.loc s.loc) "d0" = .ok (.loc s.field) := by
  simp only [Memory.member,l.recordAt]
  rfl

end Active

def Receiver (m : Memory) (s : Site) :=
  ∃ a, m.lookup "this" = .ok (.loc a) ∧ m.load (.loc a) = .ok (.ptr s.loc)

structure Inside (m : Memory) (s : Site) (q : Point) (phase : Phase := .live) : Prop where
  active : Active m s phase
  cell : Slot m s.field (s.image q) 0 (.ptr .int) .live (ptr q)
  receiver : Receiver m s

abbrev localMem (s : Site) (arg : Method.Arg) (m : Memory) := Method.body cls s.loc arg m

theorem Ready.inside (h : Ready m s q) (name : arg.distinct) :
    Inside (localMem s arg m) s q := by
  have localReady : Ready (localMem s arg m) s q :=
    h.transport (Method.runtime h.runtime) (fun _ lt _ => Method.prior lt)
  exact ⟨localReady.layout.active,localReady.cell,Method.receiver name h.nz⟩

theorem Receiver.self (h : Receiver m s) (pos : String) :
    Eval p (Source.self pos) m (.ptr s.loc) m := by
  obtain ⟨a,name,ptr⟩ := h
  exact Eval.cast (Eval.var name) (by decide) ptr

theorem Inside.field (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos) m (.loc s.field) m :=
  Eval.member (Eval.dereference (h.receiver.self pos) h.active.designate) h.active.member

theorem Inside.read (h : Inside m s q phase) (pos : String) :
    Eval p (Source.read pos) m (ptr q) m :=
  eval_read (h.field pos) h.cell (ptr_readable q)

theorem eval_null (pos : String) : Eval p (Source.null pos) m (ptr none) m :=
  Eval.cast Eval.lit (by decide) rfl

theorem Inside.write {e : Expr} (h : Inside m s q) (pos : String)
    (rhs : Eval p e m (ptr r) m) :
    Exec p (Source.write pos e) m (put m s.field (s.image q) (ptr r)) :=
  Exec.discard (eval_assign rhs (h.field pos) h.cell)

end Theseus.Library.Unique
