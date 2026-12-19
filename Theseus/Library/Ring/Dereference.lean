import Theseus.Library.Ring.Iterator

/-! Dereference only a logical position strictly before the end.
The member function returns a glvalue into the borrowed range and
does not perform the client's lvalue-to-rvalue conversion. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed Circular

variable {p : Program} {m : Memory} {a : Addr} {b c r : Block}
  {it : IteratorSite} {s : Site} {q : Buffer Int} {j cost : Nat}
  {k : Code} {vs stack : Stack} {i : Info} {order : List Nat}
  {fn : String} {ty : Ty} {arg : Method.Arg} {stmts : List Stmt} {v : Value}

theorem iterator_enter (h : Receiver m it.loc b iteratorName)
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) = some (Source.iteratorMethod fn arg ty stmts))
    (valid : arg.valid m) (hd : gather order stack = (.ptr it.loc :: arg.values,vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + arg.cost ≤ 2^31) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (stmts.map Instr.exec ++ exitCode fn ty k) vs (iteratorBody it arg m)) := by
  refine (Method.enter_checked (arg := arg) (cls := iteratorName)
    (code := .seq [.block stmts]) (result := ty) (barrier := true) plain defn
    (phase _ _) h.runtime space valid h.mostDerived h.checkCall h.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

theorem iterator_leave (one : arg.cost = 1) :
    To p (.live (.jump .ret :: exitCode fn ty k) (v :: vs)
      (Method.padded (iteratorBody it arg m) cost))
      (.live k (v :: vs) (Method.padded m (cost+1))) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: k) (v :: vs)
    (Method.padded (Method.frame iteratorName it.loc arg m) cost)) rfl rfl ?_
  exact (Method.leave_padded one cost).trans (Segment.one rfl rfl)

def derefEvents (m : Memory) : Logic.Word := [.adopted ⟨⟨m.blocks.size+6,0⟩,0,""⟩]

theorem deref_call (link : Header.Linked library p) (h : Cursor it m s.loc j b c)
    (read : Readable s m q r) (pos : 0 < q.capacity) (fits : q.head + j < 2^64)
    (phase : Object.Ordinary k) (space : m.blocks.size + 10 ≤ 2^31) :
    Segment p (.live (.eval Source.deref :: k) vs (iteratorBody it .none m))
      (.live k (.loc (advance s.base (slot q.capacity q.head j)) :: vs)
        (Method.padded (iteratorBody it .none m) 9)) (derefEvents m) := by
  let mid := iteratorBody it .none m
  have size : mid.blocks.size = m.blocks.size+1 := by
    simp [mid,Memory.enter,Method.frame_size,Method.Arg.cost]
  have inside : Readable s mid q r := read.inIterator
  have parent : Eval p Source.parentAddress mid (.ptr s.loc) mid := by
    apply Object.addressOf _ (by simp [Memory.address,inside.receiver.element,inside.direct,
      Bind.bind,Except.bind,Pure.pure,Except.pure])
    exact Eval.dereference (h.readParent (arg := .none) trivial _) inside.receiver.designate
  have events : derefEvents m = atEvents mid := by rw [atEvents,size]; rfl
  rw [events]
  refine Arguments.call2 (C := fun state => Segment p state
      (.live k (.loc (advance s.base (slot q.capacity q.head j)) :: vs) (Method.padded mid 9))
      (atEvents mid)) (fun _ _ step rest => step.trans rest) ?_ parent
      (h.readPosition (arg := .none) trivial "975:27") ?_
  · exact Segment.next (w := []) (v := atEvents mid) (fun _ _ => rfl)
  · intro order args hd
    exact at_ref (m := mid) link inside.receiver inside.direct inside.index inside.cap pos fits
      inside.data inside.range hd phase (by omega)

theorem deref (link : Header.Linked library p) (h : Cursor it m s.loc j b c)
    (read : Readable s m q r) (head : q.head < q.capacity) (bound : q.count ≤ q.capacity)
    (limit : q.capacity ≤ 2^32) (valid : j < q.count)
    (hd : gather order stack = ([.ptr it.loc],vs))
    (phase : Object.Ordinary k) (space : m.blocks.size + 10 ≤ 2^31) :
    Segment p (.live (.invoke i derefName order :: k) stack m)
      (.live k (.loc (advance s.base (slot q.capacity q.head j)) :: vs)
        (Method.padded m 10)) (derefEvents m) := by
  let tail := Instr.jump .ret :: exitCode derefName .int k
  refine (iterator_enter (arg := .none) (ty := .int) (stmts := [.ret (some Source.deref)])
    h.receiver rfl (Source.deref_def link) trivial hd phase
    (by change m.blocks.size+1 ≤ 2^31; omega)).trans ?_
  refine Segment.lead (u := .live (.eval Source.deref :: tail) vs (iteratorBody it .none m))
    rfl rfl ?_
  refine (deref_call (k := tail) link h read (by omega) (by omega) (fun m v => phase m v)
    space).follow ?_
  exact iterator_leave (arg := .none) (cost := 9) rfl

end Theseus.Library.Ring
