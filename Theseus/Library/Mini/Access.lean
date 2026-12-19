import Theseus.Library.Mini.Backing
import Theseus.Library.Mini.Ownership

/-! Receiver and member access inside an arbitrary active method.
The current field values and table cells come from the spatial view. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

structure Inside (m : Memory) (s : Site) (q : State) (phase := Phase.live) : Prop where
  vector : VectorAt m s q phase
  receiver : ∃ a, m.lookup "this" = .ok (.loc a) ∧ m.load (.loc a) = .ok (.ptr s.loc)

variable {m : Memory} {s : Site} {q : State} {phase : Phase} {arg : Method.Arg}
  {p : Program} {i : Nat} {x : Item}

abbrev localMem (s : Site) (arg : Method.Arg) (m : Memory) := Method.body cls s.loc arg m

theorem Ready.body (h : Ready m s q phase) : Ready (localMem s arg m) s q phase :=
  h.extend (fun _ lt => Method.prior lt) (Method.runtime h.runtime)

theorem VectorAt.inside (v : VectorAt m s q phase) (distinct : arg.distinct) :
    Inside (localMem s arg m) s q phase := by
  have lt := (Array.getElem?_eq_some_iff.mp v.layout.direct.present).choose
  exact ⟨v.transport (fun _ _ lt => Method.prior lt) (Method.runtime v.layout.direct.runtime),
    Method.receiver distinct (by omega)⟩

namespace Inside

theorem self (h : Inside m s q phase) (pos : String) :
    Eval p (Source.self pos) m (.loc s.loc) m := by
  obtain ⟨a,look,read⟩ := h.receiver
  exact Eval.dereference (Eval.cast (Eval.var look) (by decide) read) h.vector.layout.direct.designate

theorem plan (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos Source.plan) m (.loc s.plan) m :=
  Eval.member (h.self pos)
    (h.vector.layout.direct.member (f := ⟨"d12",false,some s.plan,0⟩) rfl rfl)

theorem data (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos Source.data) m (.loc s.data) m :=
  Eval.member (h.self pos)
    (h.vector.layout.direct.member (f := ⟨"d13",false,some s.data,8⟩) rfl rfl)

theorem count (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos Source.count) m (.loc s.count) m :=
  Eval.member (h.self pos)
    (h.vector.layout.direct.member (f := ⟨"d14",false,some s.count,16⟩) rfl rfl)

theorem capacity (h : Inside m s q phase) (pos : String) :
    Eval p (Source.field pos Source.capacity) m (.loc s.capacity) m :=
  Eval.member (h.self pos)
    (h.vector.layout.direct.member (f := ⟨"d15",false,some s.capacity,20⟩) rfl rfl)

theorem loadPlan (h : Inside m s q phase) (pos : String) :
    Eval p (Source.load pos Source.plan) m (.ptr q.plan.loc) m :=
  eval_read (h.plan pos) h.vector.plan (by intro bad; cases bad)

theorem loadData (h : Inside m s q phase) (pos : String) :
    Eval p (Source.load pos Source.data) m (.ptr q.ptr) m :=
  eval_read (h.data pos) h.vector.data (by intro bad; cases bad)

theorem loadCount (h : Inside m s q phase) (pos : String) :
    Eval p (Source.load pos Source.count) m (.num q.size) m :=
  eval_read (h.count pos) h.vector.count (by intro bad; cases bad)

theorem loadCapacity (h : Inside m s q phase) (pos : String) :
    Eval p (Source.load pos Source.capacity) m (.num q.cap) m :=
  eval_read (h.capacity pos) h.vector.capacity (by intro bad; cases bad)

theorem element {idx : Expr} (h : Inside m s q phase) (r : Ready m s q phase)
    (borrow : q.Borrow i x) (pos index : String) (read : Eval p idx m (.num i) m) :
    Eval p (Source.element pos index idx) m (.loc x.loc) m := by
  have target := (r.items _ borrow.mem).layout.direct.designate
  have base := h.loadData (p := p) index
  have table := r.table
  unfold State.Borrow at borrow
  rcases q with ⟨plan,j,xs,cap⟩
  cases table with
  | zero => simp at borrow
  | live t => exact Eval.dereference (t.table.read base read (slots_live borrow _)) target

end Inside
end Theseus.Library.Mini
