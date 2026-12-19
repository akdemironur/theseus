import Theseus.Library.IntList.Physical
import Theseus.Library.IntList.Syntax

namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {p : Program} {m out : Memory} {s : Site} {a b : Addr} {phase : Phase}
  {n : Node} {xs : List Node} {arg : Method.Arg} {e : Expr}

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
