import Theseus.Logic.RecordAccess
import Theseus.Library.Queue.Syntax
import Theseus.Library.Queue.Layout
import Theseus.Logic.GuardLocal
import Theseus.Logic.IndexedRules

/-! Resolve the receiver, the non-virtual call checks, and the actual
member selections without fixing the caller's scopes or storage prefix. -/

namespace Theseus.Library.Queue
open Circular Logic Logic.Indexed

variable {p : Program} {m : Memory} {s : Site} {q : Buffer Int}

namespace Layout

theorem address (l : Layout m s) : m.address (.loc s.loc) = .ok (.ptr s.loc) := by
  simp [Memory.address,l.element,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]

private theorem access (l : Layout m s) : RecordAccess m s.loc s.header cls :=
  ⟨l.element,rfl,.inl rfl,rfl,rfl⟩

theorem recordAt (l : Layout m s) : m.recordAt s.loc = .ok (s.loc,s.header) := l.access.recordAt

theorem receiver (l : Layout m s) : m.receiver (.ptr s.loc) = .ok (s.loc,s.header) := l.access.receiver

theorem mostDerived (l : Layout m s) : m.mostDerived (.ptr s.loc) = .ok (.loc s.loc) := l.access.mostDerived

theorem checkCall (l : Layout m s) : m.checkCall (.loc s.loc) = .ok () := l.access.checkCall (.inl rfl)

theorem recordName (l : Layout m s) : m.recordName (.ptr s.loc) = .ok cls := l.access.recordName

theorem designate (l : Layout m s) : m.designate (.ptr s.loc) = .ok (.loc s.loc) := l.access.designate

theorem member (l : Layout m s) (f : Field) :
    m.member (.loc s.loc) f.id = .ok (.loc (f.addr s)) := by
  simp [Memory.member,l.recordAt,Bind.bind,Except.bind,Pure.pure,Except.pure]
  cases f <;> rfl

end Layout

structure Inside (m : Memory) (s : Site) (q : Buffer Int) : Prop where
  ready : Ready m s q
  receiver : ∃ a, m.lookup "this" = .ok (.loc a) ∧ m.load (.loc a) = .ok (.ptr s.loc)

theorem Inside.field (h : Inside m s q) (site : String) (f : Field) :
    Eval p (Source.field site f.id f.ty) m (.loc (f.addr s)) m := by
  obtain ⟨a,hname,hptr⟩ := h.receiver
  exact Eval.member (Eval.dereference (Eval.cast (Eval.var hname) (by decide) hptr)
    h.ready.layout.designate) (h.ready.layout.member f)

theorem Inside.read (h : Inside m s q) (site : String) (f : Field) :
    Eval p (Source.readField site f.id f.ty) m (f.value s q) m :=
  eval_read (h.field site f) (h.ready.fields f) (by cases f <;> intro e <;> cases e)

end Theseus.Library.Queue
