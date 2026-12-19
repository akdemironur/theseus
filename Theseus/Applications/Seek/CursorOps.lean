import Theseus.Applications.Seek.Traversal
import Theseus.Applications.Seek.Cursors
import Theseus.Applications.Seek.Operators

/-! Apply all three iterator operations in the imported loop. The
post-increment state still has the same two cursor objects and bindings.
Only the value of the first cursor's member changes. -/
namespace Theseus.Applications.Seek.Objects
open Library Library.Search
open Logic Logic.Indexed Logic.Iter

variable [labels : Labels]
variable {d : Template} {w : Window d} {m : Memory} {n : Names}
  {p : Program} {i count : Nat} {k : Code} {vs : Stack} {info : Info}
  {δ : Symbols} {order : List Nat} {stack : Stack} {xs : List Int}

omit labels in
theorem name (fresh : n.Fresh) :
    (localAt w n m i count).lookup n.it = .ok (.loc (left w n m).cursor.loc) := by
  obtain ⟨_,_,_,_,_,ne⟩ := facts fresh
  simp [Memory.lookup,scopes,scope,List.lookup,beq_eq_false_iff_ne.mpr ne]
  rfl

omit labels in
theorem stop :
    (localAt w n m i count).lookup n.stop = .ok (.loc (right w n m i).cursor.loc) := by
  simp [Memory.lookup,scopes,scope,List.lookup,right,left,Frame.cursor,Frame.after]
  rfl

theorem read (inputs : Inputs w m) (fresh : n.Fresh) :
    let mid := localAt w n m i count
    Eval p (resultPtr d n .object) mid (.ptr (w.owner.addr i)) mid := by
  have cur := lhs (n := n) (i := i) (count := count) inputs
  exact eval_read (Eval.member (Eval.var (name fresh)) cur.member) cur.pointer
    (by intro eq; cases eq)

omit labels in
theorem updated (inputs : Inputs w m) :
    put (localAt w n m i count) (left w n m).cursor.field ((left w n m).ptrValue d (w.owner.addr i))
      (.ptr (w.owner.addr (i+1))) = localAt w n m (i+1) count := by
  have slot := (lhs (n := n) (i := i) (count := 0) inputs).pointer
  unfold localAt
  rw [Method.put_pad (m := active w n m i) slot]
  simp (disch := omega) [put,active,right,left,Frame.after,Frame.cursor,Frame.site,
    Frame.shape,Frame.ptrValue,OneField.member,LocalAggregate.Site.scheduled,
    LocalAggregate.Site.named,LocalAggregate.Site.loc,Array.setIfInBounds,Array.set_push,Nat.add_assoc]
  rfl

omit labels in
theorem span (inputs : Inputs w m) (le : i ≤ w.last) :
    Span (localAt w n m i count) (w.pos i) (w.pos w.last) :=
  let live := (inputs.transport (out := active w n m i) (fun _ lt => prior lt)
    inputs.data.runtime).data
  (live.transport (out := localAt w n m i count) (Object.holes_at live.bound count)
    inputs.data.runtime).span le w.bounds.2

theorem receiver (inputs : Inputs w m) (fresh : n.Fresh) (base pos : String) :
    let mid := localAt w n m i count
    Eval p (Marked.receiver d base pos n.it) mid
      (.ptr (left w n m).cursor.loc) mid :=
  Object.addressOf (Eval.cast (Eval.var (name fresh)) (by decide) rfl)
    (lhs inputs).object.address

theorem compare (checked : MatchesAt p d δ) (inputs : Inputs w m) (fresh : n.Fresh)
    (le : i ≤ w.last) (room : (localAt w n m i count).blocks.size + 2 ≤ 2^31) :
    OrdinaryEval p (Marked.more d n .object) (localAt w n m i count)
      (boolean (i != w.last)) (Method.padded (localAt w n m i count) 2) := by
  intro k vs phase
  have both := span (n := n) (count := count) inputs le
  have other : Eval p (cpp_select% (Framework.Part.operand (Marked.more d n .object) 1)) (localAt w n m i count)
      (.loc (right w n m i).cursor.loc) (localAt w n m i count) :=
    Eval.cast (Eval.var stop) (by decide) rfl
  exact Operators.compare_expr (receiver inputs fresh _ _) other
    (fun _ _ hd => Operators.unequal checked (lhs inputs) (rhs inputs) rfl both.firstValid both.lastValid
      hd phase room)

theorem current (checked : MatchesAt p d δ) (inputs : Inputs w m) (fresh : n.Fresh)
    (lt : i < w.last) (room : (localAt w n m i count).blocks.size + 1 ≤ 2^31) :
    OrdinaryEval p (Marked.current d n .object) (localAt w n m i count)
      (.loc (w.owner.addr i)) (Method.padded (localAt w n m i count) 1) := by
  intro k vs phase
  have both := span (n := n) (count := count) inputs (Nat.le_of_lt lt)
  refine Arguments.call1.trans ((receiver inputs fresh _ _ _ _).trans ?_)
  exact Operators.dereference checked (lhs inputs) both lt _ _ _ _ _ rfl phase room

theorem move (checked : MatchesAt p d δ) (inputs : Inputs w m) (fresh : n.Fresh)
    (lt : i < w.last) (room : (localAt w n m i count).blocks.size + 1 ≤ 2^31) :
    OrdinaryEval p (Marked.step d n .object) (localAt w n m i count).enter
      (.loc (left w n m).cursor.loc) (localAt w n m (i+1) (count+1)).enter := by
  intro k vs phase
  let mid := localAt w n m i count
  let f := left w n m
  have s := span (n := n) (count := count) inputs (Nat.le_of_lt lt)
  have both : Span mid.enter (w.pos i) (w.pos w.last) :=
    (s.firstValid.live.transport (out := mid.enter) rfl inputs.data.runtime).span (Nat.le_of_lt lt) w.bounds.2
  have cur := (lhs (n := n) (i := i) (count := count) inputs).transport
    (out := mid.enter) (fun _ _ => rfl) inputs.data.runtime
  have value : Eval p (cpp_select% (Framework.Part.descend (Marked.step d n .object) [0,0])) mid.enter
      (.loc f.cursor.loc) mid.enter := Eval.var (name (i := i) (count := count) fresh)
  have step : Eval p (cpp_select% (Framework.Part.operand (Marked.step d n .object) 0)) mid.enter
      (.ptr f.cursor.loc) mid.enter := Object.addressOf value cur.object.address
  have after : (localAt w n m (i+1) (count+1)).enter =
      Method.padded (put mid.enter f.cursor.field (f.ptrValue d (w.owner.addr i))
        (.ptr (w.pos i).next.addr)) 1 := by
    change (localAt w n m (i+1) (count+1)).enter =
      (Method.padded (put mid f.cursor.field (f.ptrValue d (w.owner.addr i))
        (.ptr (w.owner.addr (i+1)))) 1).enter
    unfold mid f
    rw [updated inputs,Method.padded_add]
  rw [after]
  refine Arguments.call1.trans ((step _ _).trans ?_)
  exact Operators.increment checked cur both lt rfl phase room

theorem dictionary (checked : MatchesAt p d δ) (layout : Layout d) (inputs : Inputs w m)
    (fresh : n.Fresh) (space : m.blocks.size + 4 ≤ 2^31) :
    Operations p w n .object m (active w n m) :=
  ⟨fun _ => size,fun _ _ lt => prior lt,fun _ => inputs.data.runtime,
    fun _ => bound fresh,fun _ _ => read inputs fresh,fun _ _ => compare checked inputs fresh,
    fun _ _ => current checked inputs fresh,fun _ _ lt room => ⟨_,move checked inputs fresh lt room⟩,
    fun _ _ => start checked layout fresh inputs space,fun _ _ _ _ => leave inputs⟩

theorem dispatch (checked : MatchesAt p d δ) (layout : Layout d) (data : Suffix w m w.first xs)
    (hd : gather order stack = ([.loc w.base,.loc w.range],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + Mode.room .object xs.length ≤ 2^31) :
    To p (.live (.invoke info (d.fn .object) order :: k) stack m)
      (.live k (.num (w.first + seek w.key xs : Nat) :: vs)
        (Method.padded m (Mode.slots .object w.key xs))) := by
  have fresh := checked.shape.locals .object
  have room : m.blocks.size + 4 ≤ 2^31 := by
    simp only [Mode.room,Mode.width,Mode.extra] at space; omega
  exact (launch data.toInputs fresh (checked.search .object) hd).trans
    ((dictionary checked layout data.toInputs fresh room).traverse data space phase)

end Theseus.Applications.Seek.Objects
