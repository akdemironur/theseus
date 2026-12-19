import Theseus.Library.Reverse.Invariant
import Theseus.Library.Reverse.Memory
import Theseus.Logic.Subscript
import Theseus.Logic.PreInc

namespace Theseus.Library.Reverse

open Logic Logic.Indexed

variable {s : Source} {p : Program} {m : Memory} {v : Vars} {i n g : Nat}
  {bi bn b : Block} {xs ys : List Int} {x y : Int}

theorem At.test (h : At s m v i n bi bn) (inv : Invariant xs ys i n)
    (limit : xs.length ≤ 2147483647) :
    Eval p s.test m (boolean (decide (0 < variant i n))) m := by
  obtain ⟨sub, lt⟩ := inv.test_arithmetic limit
  have left : Eval p (s.read 3 10 s.iId) m (.num i) m :=
    eval_read (Eval.var h.iName) h.left (by intro e; cases e)
  have right : Eval p (s.read 3 14 s.nId) m (.num n) m :=
    eval_read (Eval.var h.nName) h.right (by intro e; cases e)
  have one : Eval p (.lit (s.info 3 18) 1) m (.num 1) m := by
    have val : literal (s.info 3 18) 1 = .num 1 := by change convert .int 1 = _; rfl
    rw [← val]
    exact Eval.lit
  unfold Source.test
  refine Eval.binary (y := (n : Int)-1) left (Eval.binary right one rfl rfl rfl ?_) rfl rfl rfl ?_
  · change (integerOp .int "-" n 1).bind (fun z => Except.ok (m,z)) = _
    rw [sub]; rfl
  · change (integerOp .int "<" i (↑n-1)).bind (fun z => Except.ok (m,z)) = _
    rw [lt]; rfl

theorem At.access {j : Nat} {a : Addr} {d : Block} {id : String}
    (h : At s m v i n bi bn) (line col : Nat) (name : m.lookup id = .ok (.loc a))
    (idx : Slot m a d d.generation .int .live (.num j))
    (cell : Slot m (v.loc j) b g .int .live (.num x)) (scalar : b.elements = none) :
    Eval p (s.subscript line col id) m (.loc (v.loc j)) m := by
  obtain ⟨bp,hp⟩ := h.pointer
  exact eval_subscript (eval_read (Eval.var h.dataName) hp (by intro e; cases e))
    (eval_read (Eval.var name) idx (by intro e; cases e)) cell scalar

theorem At.decrease (h : At s m v i n bi bn) (bound : 0 < n ∧ n ≤ 2147483647) :
    Exec p s.decrease m (put m v.n bn (.num ↑(n-1))) := by
  rw [Int.natCast_sub bound.1]
  exact Exec.discard (Eval.dec (post := false) (Eval.var h.nName) rfl h.right.modifiable
    (h.right.load (by intro e; cases e)) (by unfold Fits; omega) (h.right.write _))

theorem At.increase (h : At s m v i n bi bn) (bound : i < 2147483647) :
    Exec p s.increase m (put m v.i bi (.num ↑(i+1))) := by
  rw [Int.natCast_add]
  exact Exec.discard (Eval.preinc (Eval.var h.iName) rfl h.left.modifiable
    (h.left.load (by intro e; cases e)) (by unfold Fits; omega) (h.left.write _))

theorem At.first (h : At s m v i n bi bn)
    (lhs : Slot m (v.loc i) b g .int .live (.num x))
    (rhs : Slot m (v.loc n) b g .int .live (.num y)) (scalar : b.elements = none) :
    Exec p s.first m (put m (v.loc i) b (.num y)) :=
  Exec.discard (eval_assign
    (eval_read (h.access 6 15 h.nName h.right rhs scalar) rhs (by intro e; cases e))
    (h.access 6 5 h.iName h.left lhs scalar) lhs)

theorem At.second {a : Addr} {bt : Block} (h : At s m v i n bi bn)
    (temp : m.lookup s.tmpId = .ok (.loc a)) (tmp : Slot m a bt bt.generation .int .live (.num x))
    (rhs : Slot m (v.loc n) b g .int .live (.num y)) (scalar : b.elements = none) :
    Exec p s.second m (put m (v.loc n) b (.num x)) :=
  Exec.discard (eval_assign (eval_read (Eval.var temp) tmp (by intro e; cases e))
    (h.access 7 5 h.nName h.right rhs scalar) rhs)

end Theseus.Library.Reverse
