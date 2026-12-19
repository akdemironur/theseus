import Theseus.Library.Queue.Access
import Theseus.Library.Queue.Updates
import Theseus.Library.QueueArithmetic
import Theseus.Logic.PreInc
import Theseus.Logic.Subscript

/-! Symbolic execution of both tests, circular subscripts, assignments
and prefix operations. Arithmetic uses the same bound as the list proof. -/

namespace Theseus.Library.Queue.Inside
open Logic Logic.Indexed Circular

variable {p : Program} {m : Memory} {s : Site} {q : Buffer Int} {n g j : Nat}
  {xs : List Int} {x y : Int} {b c : Block} {a : Addr}

theorem full (h : Inside m s q) :
    Eval p Source.full m (boolean ((q.count : Int) == (q.capacity : Int))) m := by
  exact Eval.binary (x := q.count) (y := q.capacity)
    (h.read "14:9" .count) (h.read "14:18" .capacity) rfl rfl rfl rfl

theorem empty (h : Inside m s q) :
    Eval p Source.empty m (boolean ((q.count : Int) == 0)) m := by
  have zero : Eval p (.lit (Source.info "21:18") 0) m (.num 0) m := Eval.lit
  exact Eval.binary (x := q.count) (y := 0) (h.read "21:9" .count) zero rfl rfl rfl rfl

theorem tail (h : Inside m s q) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) (room : xs.length < n) :
    Eval p Source.tail m (.num (slot q.capacity q.head q.count)) m := by
  obtain ⟨add,rem,_,_⟩ := rep.push_arithmetic limit room
  refine Eval.binary (x := ↑(q.head+q.count)) (y := q.capacity)
    (Eval.binary (x := q.head) (y := q.count)
      (h.read "15:11" .head) (h.read "15:18" .count) rfl rfl rfl ?_)
    (h.read "15:27" .capacity) rfl rfl rfl ?_
  · change (integerOp .int "+" q.head q.count).bind (fun z => Except.ok (m,z)) = _
    rw [add]; rfl
  · change (integerOp .int "%" ↑(q.head+q.count) q.capacity).bind (fun z => Except.ok (m,z)) = _
    rw [rem]; rfl

theorem nextHead (h : Inside m s q) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) (nonempty : 0 < xs.length) :
    Eval p Source.nextHead m (.num q.advance.head) m := by
  obtain ⟨_,add,rem,_⟩ := rep.pop_arithmetic limit nonempty
  have one : Eval p (.lit (Source.info "23:20") 1) m (.num 1) m := Eval.lit
  refine Eval.binary (x := ↑(q.head+1)) (y := q.capacity)
    (Eval.binary (x := q.head) (y := 1) (h.read "23:13" .head) one rfl rfl rfl ?_)
    (h.read "23:25" .capacity) rfl rfl rfl ?_
  · change (integerOp .int "+" q.head 1).bind (fun z => Except.ok (m,z)) = _
    rw [add]; rfl
  · change (integerOp .int "%" ↑(q.head+1) q.capacity).bind (fun z => Except.ok (m,z)) = _
    rw [rem]; rfl

theorem index (h : Inside m s q) {e : Expr} (site : String) (idx : Eval p e m (.num j) m)
    (cell : Slot m (s.cell j) b g .int .live (.num y)) (scalar : b.elements = none) :
    Eval p (Source.index site e) m (.loc (s.cell j)) m :=
  eval_subscript (h.read site .data) idx cell scalar

theorem fillCell (h : Inside m s q) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) (room : xs.length < n)
    (value : Eval p (Source.readVar "15:39" "d6") m (.num x) m)
    (cell : Slot m (s.cell (slot q.capacity q.head q.count)) b g .int .live (.num y))
    (scalar : b.elements = none) : Exec p Source.fill m (fill m s q b x) :=
  Exec.discard (eval_assign value (h.index "15:5" (h.tail rep limit room) cell scalar) cell)

theorem increase (h : Inside m s q) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) (room : xs.length < n) :
    Exec p Source.increase m (store m s q .count (q.count+1)) := by
  have count := h.ready.fields .count
  have := rep.count
  unfold store
  rw [Int.natCast_add]
  exact Exec.discard (Eval.preinc (x := q.count) (h.field "16:7" .count) rfl count.modifiable
    (count.load (by intro e; cases e)) (by unfold Fits; omega) (count.write _))

theorem copy (h : Inside m s q)
    (out : m.lookup "d7" = .ok (.loc a)) (target : Slot m a c j .int .live (.num y))
    (cell : Slot m (s.cell q.head) b g .int .live (.num x)) (scalar : b.elements = none) :
    Exec p Source.copy m (put m a c (.num x)) :=
  Exec.discard (eval_assign
    (eval_read (h.index "22:11" (h.read "22:16" .head) cell scalar) cell (by intro e; cases e))
    (Eval.var out) target)

theorem advance (h : Inside m s q) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) (nonempty : 0 < xs.length) :
    Exec p Source.advance m (store m s q .head q.advance.head) :=
  Exec.discard (eval_assign (h.nextHead rep limit nonempty) (h.field "23:5" .head)
    (h.ready.fields .head))

theorem decrease (h : Inside m s (moved q)) (rep : Represents q n xs)
    (limit : n ≤ 1073741824) (nonempty : 0 < xs.length) :
    Exec p Source.decrease m (store m s (moved q) .count q.advance.count) := by
  have count := h.ready.fields .count
  have := rep.count
  have := rep.bound
  unfold store
  change Exec p Source.decrease m (put m _ _ (.num ↑(q.count-1)))
  rw [Int.natCast_sub (by omega)]
  exact Exec.discard (Eval.dec (post := false) (x := q.count) (h.field "24:7" .count)
    rfl count.modifiable (count.load (by intro e; cases e)) (by unfold Fits; omega) (count.write _))

end Theseus.Library.Queue.Inside
