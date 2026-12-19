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

theorem recordAt (l : Layout m s) : m.recordAt s.loc = .ok (s.loc,s.header) := by
  simp [Memory.recordAt,l.element,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact ⟨rfl,rfl⟩

theorem receiver (l : Layout m s) : m.receiver (.ptr s.loc) = .ok (s.loc,s.header) := by
  simp [Memory.receiver,Memory.deref,l.element,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact l.recordAt

theorem mostDerived (l : Layout m s) : m.mostDerived (.ptr s.loc) = .ok (.loc s.loc) := by
  simp [Memory.mostDerived,l.receiver,Site.header,l.element,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem checkCall (l : Layout m s) : m.checkCall (.loc s.loc) = .ok () := by
  simp [Memory.checkCall,show (Phase.live == Phase.constructing) = false from rfl,
    Memory.receiver,l.recordAt,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem recordName (l : Layout m s) : m.recordName (.ptr s.loc) = .ok cls := by
  simp [Memory.recordName,l.receiver,Site.header,ty,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem designate (l : Layout m s) : m.designate (.ptr s.loc) = .ok (.loc s.loc) := by
  simp [Memory.designate,Memory.deref,l.element,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact fun _ => rfl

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
