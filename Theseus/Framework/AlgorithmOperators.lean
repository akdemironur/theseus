import Theseus.Framework.AlgorithmRange

/-! The inequality operator in this family compares the two pointer
members directly. Its single private receiver, including at end, differs
from the nested equality call in the first-match example. -/
namespace Theseus.Framework.Algorithm.Count
open Library Logic Logic.Iter Logic.Indexed

variable {p : Program} {m : Memory} {d : Dict} {w : Range d} {s : Cursor}
  {b c : Block} {arg : Method.Arg} {i : Nat} {info : Info} {order : List Nat}
  {stack vs : Stack} {k : Code} {result : Ty} {fn : String} {v : Value} {ss : List Stmt}

private theorem enter (h : ObjectAt d m s b) (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,d.receiver :: arg.params,result,.seq [.block ss],false⟩)
    (hd : gather order stack = (.ptr s.loc :: arg.values,vs))
    (phase : Object.Ordinary k) (room : m.blocks.size + arg.cost ≤ 2^31)
    (valid : arg.valid m) :
    To p (.live (.invoke info fn order :: k) stack m)
      (.live (ss.map Instr.exec ++ .leave :: .endCall fn result :: k) vs
        (Method.body d.cls s.loc arg m)) := by
  refine (Method.enter (arg := arg) (cls := d.cls) (code := .seq [.block ss])
    plain defn phase h.direct.runtime room valid h.direct.mostDerived
    (h.direct.checkCall (.inl h.live)) h.direct.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

private theorem finish {cls : String} {a : Addr} :
    To p (.live (.jump .ret :: .leave :: .endCall fn result :: k) (v::vs)
        (Method.body cls a arg m))
      (.live k (v::vs) (Method.padded m arg.cost)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (v::vs) (Method.frame cls a arg m))
    rfl rfl Method.leave

private theorem ObjectAt.member (h : ObjectAt d m s b) {a : Addr} :
    (Method.body d.cls a arg m).member (.loc s.loc) d.field = .ok (.loc s.field) :=
  by
    have direct : Method.Direct (Method.body d.cls a arg m) s.loc b d.cls :=
      h.direct.transport (Method.prior (Array.getElem?_eq_some_iff.mp h.direct.present).choose)
        (Method.runtime h.direct.runtime)
    exact direct.member h.field.choose_spec.1 h.field.choose_spec.2

private theorem ObjectAt.here (h : ObjectAt d m w.it b) (ready : Ready w m i c)
    (fresh : arg.distinct) (pos : String) :
    let mid := Method.body d.cls w.it.loc arg m
    Eval p (d.here pos) mid (.ptr (w.owner.addr i)) mid :=
  eval_read (Eval.member (h.direct.self fresh) h.member) (Method.slot ready.pointer) (by simp)

private theorem ObjectAt.address (h : ObjectAt d m w.it b) (bound : Bound w m)
    (pos target : String) : Eval p (d.thisPtr pos target) m (.ptr w.it.loc) m :=
  Object.addressOf (Eval.cast (Eval.var bound.it) (by decide) rfl) h.direct.address

private theorem Ready.inside (h : Ready w m i c) :
    Span (Method.body d.cls w.it.loc arg m) (w.pos i) (w.pos w.last) :=
  let live := h.span.firstValid.live
  (live.transport (Method.prior live.bound) (Method.runtime live.runtime)).span h.span.ordered w.endBound

theorem Accepted.objectTest (ok : Accepted p d) (mode : d.mode = .object)
    (h : Ready w m i c) (bound : Bound w m) (room : m.blocks.size + 1 ≤ 2^31) :
    OrdinaryEval p d.more m (boolean (i != w.last)) (Method.padded m 1) := by
  obtain ⟨_,left⟩ := h.left.object mode
  obtain ⟨z,right⟩ := h.right.object mode
  obtain ⟨_,slot⟩ := h.endSlot
  have seen := ok.operator d.unequal (by simp [Dict.schema,mode])
  unfold Dict.more
  rw [mode]
  refine OrdinaryEval.call2 (left.address bound _ _) (Eval.var bound.stop) ?_
  intro order args vs k hd phase
  let arg := Method.Arg.record d.other d.cls w.stop.loc
  let rhs := Dict.load "13:66" d.ptr (d.member "13:66" (Dict.var "13:66" d.obj d.other))
  let expr := Expr.binary (Dict.info "13:55" .bool) "!=" (d.here "13:55") rhs
  refine (enter (arg := arg) (fn := d.neq) (ss := [.ret (some expr)]) (result := .bool)
    left (by simp only [isVirtual,Dict.neq,String.toList_append]; rfl) seen hd phase
    room ⟨z,right.direct.element⟩).trans ?_
  let mid := Method.body d.cls w.it.loc arg m
  have later : Eval p rhs mid (.ptr (w.owner.addr w.last)) mid :=
    eval_read (Eval.member (Eval.var Method.record) right.member) (Method.slot slot) (by simp)
  have span := h.inside (arg := arg)
  have test : Eval p expr mid (boolean (i != w.last)) mid :=
    span.firstValid.live.ne span.firstValid.bound w.endBound rfl (fun _ _ => rfl)
      (left.here (arg := arg) h ok.unshadowed "13:55") later
  exact (Arguments.ret test).trans finish

theorem Accepted.objectAccess (ok : Accepted p d) (mode : d.mode = .object)
    (h : Ready w m i c) (bound : Bound w m) (lt : i < w.last)
    (room : m.blocks.size + 1 ≤ 2^31) :
    OrdinaryEval p d.current m (.loc (w.owner.addr i)) (Method.padded m 1) := by
  obtain ⟨_,left⟩ := h.left.object mode
  have seen := ok.operator d.deref (by simp [Dict.schema,mode])
  unfold Dict.current
  rw [mode]
  intro k vs phase
  refine Arguments.call1.trans ((left.address (p := p) bound "22:9" "22:10" _ _).trans ?_)
  let expr := Expr.unary (Dict.info "8:39" d.elem .lvalue) "*" false (d.here "8:40")
  refine (enter (arg := .none) (fn := d.read) (ss := [.ret (some expr)]) (result := d.elem)
    left (by simp only [isVirtual,Dict.read,String.toList_append]; rfl) seen rfl phase
    room trivial).trans ?_
  exact (Arguments.ret ((h.inside (arg := .none)).dereference lt
    (left.here (arg := .none) h trivial "8:40"))).trans finish

theorem Accepted.objectMove (ok : Accepted p d) (mode : d.mode = .object)
    (h : Ready w m i c) (bound : Bound w m) (lt : i < w.last)
    (room : m.blocks.size + 1 ≤ 2^31) :
    OrdinaryEval p d.step m (.loc w.it.loc) (Method.padded (moved w m i c) 1) := by
  obtain ⟨_,left⟩ := h.left.object mode
  have seen := ok.operator d.increment (by simp [Dict.schema,mode])
  unfold Dict.step
  rw [mode]
  intro k vs phase
  let addr := Expr.unary (Dict.info "23:5" (.ptr d.obj)) "&" false (Dict.var "23:7" d.obj d.it)
  have ptr : Eval p addr m (.ptr w.it.loc) m :=
    Object.addressOf (Eval.var bound.it) left.direct.address
  refine Arguments.call1.trans ((ptr _ _).trans ?_)
  let target := d.member "10:7" (d.self "10:7" "10:7")
  let expr := Expr.unary (Dict.info "10:5" d.ptr .lvalue) "++" false target
  refine (enter (arg := .none) (fn := d.inc) (result := d.obj)
    (ss := [.eval expr,.ret (some (d.self "11:12" "11:13"))])
    left (by simp only [isVirtual,Dict.inc,String.toList_append]; rfl) seen rfl phase
    room trivial).trans ?_
  let mid := Method.body d.cls w.it.loc .none m
  have lhs : Eval p target mid (.loc w.it.field) mid :=
    Eval.member (left.direct.self trivial) left.member
  have slot : Slot m w.it.field c w.it.generation (.ptr w.owner.ty) .live
      (.ptr (w.owner.addr i)) := by rw [w.ty]; exact h.pointer
  have move := ((h.inside (arg := .none)).increment (info := Dict.info "10:5" d.ptr .lvalue)
    lt lhs (Method.slot slot)).1
  rw [Method.put_body slot] at move
  refine (Exec.discard move _ _).trans ?_
  obtain ⟨_,after⟩ := (h.step lt).left.object mode
  exact (Arguments.ret (after.direct.self (arg := .none) trivial)).trans finish

theorem Accepted.provider (ok : Accepted p d) : Operations p d := by
  constructor
  · intro w m i c h bound room
    refine ⟨?_,Method.padded_size⟩
    change OrdinaryEval p d.more m _ _
    cases mode : d.mode with
    | raw =>
      obtain ⟨_,slot⟩ := h.endSlot
      have it := bound.it
      have stop := bound.stop
      rw [h.left.raw mode] at it
      rw [h.right.raw mode] at stop
      unfold Dict.more
      rw [mode]
      exact OrdinaryEval.plain (h.span.firstValid.live.ne h.span.firstValid.bound w.endBound
        rfl (fun _ _ => rfl) (eval_read (Eval.var it) h.pointer (by simp))
        (eval_read (Eval.var stop) slot (by simp)))
    | object =>
      rw [mode] at room
      exact ok.objectTest mode h bound room
  · intro w m i c h bound lt room
    refine ⟨?_,Method.padded_size⟩
    change OrdinaryEval p d.current m _ _
    cases mode : d.mode with
    | raw =>
      have it := bound.it
      rw [h.left.raw mode] at it
      unfold Dict.current
      rw [mode]
      exact OrdinaryEval.plain (h.span.dereference lt
        (eval_read (Eval.var it) h.pointer (by simp)))
    | object =>
      rw [mode] at room
      exact ok.objectAccess mode h bound lt room
  · intro w m i c h bound lt room
    refine ⟨?_,by rw [Method.padded_size,h.effect.size]; rfl⟩
    change OrdinaryEval p d.step m _ _
    cases mode : d.mode with
    | raw =>
      have it := bound.it
      rw [h.left.raw mode] at it ⊢
      have slot : Slot m w.it.field c w.it.generation (.ptr w.owner.ty) .live
          (.ptr (w.owner.addr i)) := by rw [w.ty]; exact h.pointer
      unfold Dict.step
      rw [mode]
      exact OrdinaryEval.plain (h.span.increment lt (Eval.var it) slot).1
    | object =>
      rw [mode] at room
      exact ok.objectMove mode h bound lt room

end Theseus.Framework.Algorithm.Count
