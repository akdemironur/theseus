import Theseus.Logic.GuardLocal
import Theseus.Logic.StableRules
import Theseus.Library.IntList.Reach
import Theseus.Library.IntList.Syntax
import Theseus.Library.Method

/-! The active receiver is valid during an ordinary call and during
destruction. A member read uses its slot, independently of other nodes. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {s : Site} {a b : Addr} {phase : Phase}
  {n : Node} {xs : List Node} {arg : Method.Arg} {e : Expr}

def Guarded (m : Memory) := m.blocks[0]? = some none

theorem Guarded.nz (h : Guarded m) : m.blocks.size ≠ 0 :=
  Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp h).choose

structure Active (m : Memory) (s : Site) (phase : Phase) : Prop where
  alive : phase = .live ∨ phase = .destroying
  element : m.element s.loc = .ok (s.header phase)

theorem Layout.active (l : Layout m s xs phase) (ok : phase = .live ∨ phase = .destroying) :
    Active m s phase :=
  ⟨ok,by simp [Memory.element,Memory.storageAt,Site.loc,l.nz,l.header,Site.header]⟩

namespace Active

theorem address (l : Active m s phase) : m.address (.loc s.loc) = .ok (.ptr s.loc) := by
  simp [Memory.address,l.element,Site.header,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem recordAt (l : Active m s phase) :
    m.recordAt s.loc = .ok (s.loc,s.header phase) := by
  simp only [Memory.recordAt,l.element]
  rcases l.alive with rfl|rfl <;> rfl

theorem receiver (l : Active m s phase) : m.receiver (.ptr s.loc) = .ok (s.loc,s.header phase) := by
  simp [Memory.receiver,Memory.deref,l.element,Bind.bind,Except.bind,Pure.pure,Except.pure]
  exact l.recordAt

theorem mostDerived (l : Active m s phase) : m.mostDerived (.ptr s.loc) = .ok (.loc s.loc) := by
  simp [Memory.mostDerived,l.receiver,Site.header,l.element,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem recordName (l : Active m s phase) : m.recordName (.ptr s.loc) = .ok cls := by
  simp [Memory.recordName,l.receiver,Site.header,ty,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem checkCall (l : Active m s phase) : m.checkCall (.loc s.loc) = .ok () := by
  simp only [Memory.checkCall,Memory.receiver,l.recordAt,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rcases l.alive with rfl|rfl <;> rfl

theorem designate (l : Active m s phase) : m.designate (.ptr s.loc) = .ok (.loc s.loc) := by
  simp only [Memory.designate,Memory.deref,l.element,Bind.bind,Except.bind]
  rcases l.alive with rfl|rfl <;> rfl

theorem member (l : Active m s phase) : m.member (.loc s.loc) "d4" = .ok (.loc s.field) := by
  simp only [Memory.member,l.recordAt]
  rfl

end Active

structure Inside (m : Memory) (s : Site) (a : Addr) (phase := Phase.live) : Prop where
  active : Active m s phase
  head : Slot m s.field (s.member (.ptr a)) 0 ptrTy .live (.ptr a)
  receiver : ∃ d, m.lookup "this" = .ok (.loc d) ∧ m.load (.loc d) = .ok (.ptr s.loc)

abbrev localMem (s : Site) (arg : Method.Arg) (m : Memory) := Method.body cls s.loc arg m

theorem Guarded.frame (g : Guarded m) : Guarded (localMem s arg m) :=
  (Method.prior (Nat.pos_of_ne_zero g.nz)).trans g

theorem Ready.inside (h : Ready m s xs phase) (active : phase = .live ∨ phase = .destroying)
    (distinct : arg.distinct) : Inside (localMem s arg m) s (top xs) phase := by
  have next : Ready (localMem s arg m) s xs phase :=
    h.transport (fun j mem => Method.prior (h.layout.owned mem)) (Method.runtime h.runtime)
  exact ⟨next.layout.active active,next.field,Method.receiver distinct (by have := h.layout.bound; omega)⟩

theorem Inside.stable_obj (h : Inside m s a phase) (pos : String) :
    Stable.Eval p (Source.objectAt pos) m (.loc s.loc) m := by
  obtain ⟨_,name,read⟩ := h.receiver
  exact Stable.Eval.dereference (Stable.Eval.cast (Stable.Eval.var name) (by decide) read) h.active.designate

theorem Inside.stable_field (h : Inside m s a phase) (pos : String) :
    Stable.Eval p (Source.head pos) m (.loc s.field) m :=
  Stable.Eval.member (h.stable_obj pos) h.active.member

theorem Inside.stable_read (h : Inside m s a phase) (pos : String) :
    Stable.Eval p (Source.read pos) m (.ptr a) m :=
  Stable.eval_read (h.stable_field pos) h.head (by intro eq; cases eq)

theorem Inside.stable_write (h : Inside m s a phase) (pos : String) (rhs : Stable.Eval p e m (.ptr b) m) :
    Stable.Exec p (Source.assign pos (Source.head pos) e) m (put m s.field (s.member (.ptr a)) (.ptr b)) :=
  Stable.Exec.discard (Stable.eval_assign rhs (h.stable_field pos) h.head)

theorem stable_null (pos : String) : Stable.Eval p (Source.null pos) m (.ptr .null) m :=
  Stable.Eval.cast Stable.Eval.lit (by decide) rfl

theorem Inside.obj (h : Inside m s a phase) (pos : String) :
    Eval p (Source.objectAt pos) m (.loc s.loc) m := (h.stable_obj pos).plain

theorem Inside.field (h : Inside m s a phase) (pos : String) :
    Eval p (Source.head pos) m (.loc s.field) m := (h.stable_field pos).plain

theorem Inside.read (h : Inside m s a phase) (pos : String) :
    Eval p (Source.read pos) m (.ptr a) m := (h.stable_read pos).plain

theorem Inside.write (h : Inside m s a phase) (pos : String) (rhs : Eval p e m (.ptr b) m) :
    Exec p (Source.assign pos (Source.head pos) e) m (put m s.field (s.member (.ptr a)) (.ptr b)) :=
  Exec.discard (eval_assign rhs (h.field pos) h.head)

theorem eval_null (pos : String) : Eval p (Source.null pos) m (.ptr .null) m :=
  (stable_null pos).plain

theorem Chain.null_eq (h : Chain m xs) (g : Guarded m)
    (ctx : Inside m s (top xs) phase) (l r : String) :
    Eval p (Source.test l "==" r) m (boolean xs.isEmpty) m := by
  cases h with
  | nil => exact Eval.null_eq g rfl (fun _ _ => rfl) (ctx.read l) (eval_null r)
  | @cons n _ node _ =>
    have test := Eval.null_eq (p := p) (i := Source.info l .bool) (j := n.root) g rfl
      (l := Source.read l) (r := Source.null r) (fun _ _ => rfl) (ctx.read l) (eval_null r)
    rw [beq_eq_false_iff_ne.mpr node.nz] at test
    exact test

theorem Chain.stable_ne (h : Chain m xs) (g : Guarded m)
    (ctx : Inside m s (top xs) phase) (l r : String) :
    Stable.Eval p (Source.test l "!=" r) m (boolean (!xs.isEmpty)) m := by
  cases h with
  | nil => exact Stable.Eval.null_ne g rfl (fun _ _ => rfl) (ctx.stable_read l) (stable_null r)
  | @cons n _ node _ =>
    have test := Stable.Eval.null_ne (p := p) (i := Source.info l .bool) (j := n.root) g rfl
      (l := Source.read l) (r := Source.null r) (fun _ _ => rfl) (ctx.stable_read l) (stable_null r)
    rw [bne_iff_ne.mpr node.nz] at test
    exact test

theorem Chain.null_ne (h : Chain m xs) (g : Guarded m)
    (ctx : Inside m s (top xs) phase) (l r : String) :
    Eval p (Source.test l "!=" r) m (boolean (!xs.isEmpty)) m :=
  (h.stable_ne g ctx l r).plain

theorem NodeAt.designate (h : NodeAt m n b) : m.designate (.ptr n.loc) = .ok (.loc n.loc) := by
  simp only [Memory.designate,Memory.deref,h.element,Bind.bind,Except.bind]
  rfl

theorem NodeAt.stable_selected (h : NodeAt m n b) (pos id : String)
    (ptr : Stable.Eval p (Source.readVar pos id) m (.ptr n.loc) m) :
    Stable.Eval p (Source.select pos id "d3") m (.loc n.next) m :=
  Stable.Eval.member (Stable.Eval.dereference ptr h.designate) h.link

theorem NodeAt.stable_next (h : NodeAt m n b) (pos id : String)
    (ptr : Stable.Eval p (Source.readVar pos id) m (.ptr n.loc) m) :
    Stable.Eval p (Source.next pos id) m (.ptr b) m :=
  Stable.eval_read (h.stable_selected pos id ptr) h.next (by intro eq; cases eq)

theorem NodeAt.selected (h : NodeAt m n b) (pos id : String)
    (ptr : Eval p (Source.readVar pos id) m (.ptr n.loc) m) :
    Eval p (Source.select pos id "d3") m (.loc n.next) m :=
  Eval.member (Eval.dereference ptr h.designate) h.link

theorem NodeAt.read_next (h : NodeAt m n b) (pos id : String)
    (ptr : Eval p (Source.readVar pos id) m (.ptr n.loc) m) :
    Eval p (Source.next pos id) m (.ptr b) m :=
  eval_read (h.selected pos id ptr) h.next (by intro eq; cases eq)

theorem NodeAt.read_value (h : NodeAt m n b) (pos id : String)
    (ptr : Eval p (Source.readVar pos id) m (.ptr n.loc) m) :
    Eval p (.cast (Source.info pos .int) "LValueToRValue" (Source.select pos id "d2" .int))
      m (.num n.value) m := by
  have field : m.member (.loc n.loc) "d2" = .ok (.loc n.data) := by
    simp only [Memory.member,h.recordAt]; rfl
  exact eval_read (Eval.member (Eval.dereference ptr h.designate) field) h.data (by intro eq; cases eq)

end Theseus.Library.IntList
