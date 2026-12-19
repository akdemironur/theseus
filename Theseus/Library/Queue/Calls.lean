import Theseus.Library.Method
import Theseus.Library.Queue.Expressions
import Theseus.Logic.ManyRules

/-! Whole invocations in any program linked against queue.hpp. Both
argument permutations are admitted through gather. Every path discharges
all block exits and the private receiver's lifetime. -/

namespace Theseus.Library.Queue
open Logic Logic.Indexed Circular

variable {p : Program} {m : Memory} {s : Site} {q : Buffer Int}
    {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
    {arg : Method.Arg} {fn : String} {result : Ty} {ss : List Stmt}

abbrev localMem (s : Site) (arg : Method.Arg) (m : Memory) :=
  Method.body cls s.loc arg m

theorem Ready.inside (h : Ready m s q) (name : arg.distinct) :
    Inside (localMem s arg m) s q := by
  have := h.layout.bound
  refine ⟨h.transport (fun _ _ hi => Method.prior (by omega)) (Method.runtime h.runtime),?_⟩
  exact Method.receiver name (by omega)

def exitCode (fn : String) (result : Ty) (k : Code) : Code := .leave :: .endCall fn result :: k

private theorem start (h : Ready m s q) (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,Source.receiver :: arg.params,result,.seq [.block ss],false⟩)
    (hd : gather order stack = (.ptr s.loc :: arg.values,vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + arg.cost ≤ 2^31) (valid : arg.valid m) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (ss.map Instr.exec ++ exitCode fn result k) vs (localMem s arg m)) := by
  have l := h.layout
  refine (Method.enter (arg := arg) (cls := cls) (code := .seq [.block ss]) plain defn
    phase h.runtime space valid l.mostDerived l.checkCall l.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

private theorem finish {v : Value} :
    To p (.live (.jump .ret :: exitCode fn result k) (v :: vs) (localMem s arg m))
      (.live k (v :: vs) (retired m arg.cost)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (v :: vs) (Method.frame cls s.loc arg m)) rfl rfl ?_
  exact Method.leave

private theorem accept {site : String} :
    To p (.live (.exec (Source.retBool site 1) :: exitCode fn result k) vs (localMem s arg m))
      (.live k (.num 1 :: vs) (retired m arg.cost)) :=
  (Arguments.ret Eval.lit).trans finish

private theorem proceed {e : Expr} (site : String) (h : Eval p e m (.num 0) m) :
    Exec p (Source.reject e site) m m := by
  intro k vs
  refine To.step (u := .live (.eval e ::
    .choose e.info [.exec (.block [Source.retBool site 0])] [.exec .skip] :: k) vs m) rfl rfl ?_
  exact (h _ _).trans ((To.choose (b := false) rfl).trans (Exec.skip _ _))

private theorem reject {e : Expr} (site : String)
    (h : Eval p e (localMem s arg m) (.num 1) (localMem s arg m)) :
    To p (.live (.exec (Source.reject e site) :: ss.map Instr.exec ++ exitCode fn result k)
      vs (localMem s arg m)) (.live k (.num 0 :: vs) (retired m arg.cost)) := by
  let mid := localMem s arg m
  let K := ss.map Instr.exec ++ exitCode fn result k
  refine To.step (u := .live (.eval e ::
    .choose e.info [.exec (.block [Source.retBool site 0])] [.exec .skip] :: K) vs mid) rfl rfl ?_
  refine (h _ _).trans ((To.choose (b := true) rfl).trans ?_)
  refine Arguments.block.trans ?_
  refine (Arguments.ret Eval.lit).trans ((Arguments.jumpScope rfl).trans ?_)
  · have unwind_tail : unwind .ret K = .leave :: .jump .ret :: .endCall fn result :: k := by
      unfold K
      induction ss with
      | nil => rfl
      | cons _ _ ih => exact ih
    refine To.step (u := .live (.leave :: .jump .ret :: .endCall fn result :: k)
      (.num 0 :: vs) mid) ?_ rfl ?_
    · change [State.live (unwind .ret K) (.num 0 :: vs) mid] = _
      rw [unwind_tail]
    refine (To.leave rfl).trans ?_
    refine To.step (u := .live (.leave :: k) (.num 0 :: vs) (Method.frame cls s.loc arg m)) rfl rfl ?_
    exact Method.leave

variable {n g j : Nat} {xs : List Int} {x y : Int} {a : Addr} {b c : Block}

theorem size (link : Header.Linked library p) (h : Ready m s q) (rep : Represents q n xs)
    (hd : gather order stack = ([.ptr s.loc],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i sizeName order :: k) stack m)
      (.live k (.num xs.length :: vs) (retired m 1)) := by
  refine (start (arg := .none) (result := .int) (ss := Source.sizeBody)
    h rfl (Source.size_def link) hd phase space trivial).trans ?_
  rw [← rep.count]
  exact (Arguments.ret ((h.inside (arg := .none) trivial).read "28:29" .count)).trans finish

theorem push_full (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n xs) (full : xs.length = n)
    (hd : gather order stack = ([.ptr s.loc,.num x],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live k (.num 0 :: vs) (retired m 2)) := by
  refine (start (arg := .val "d6" x) (result := .bool) (ss := Source.pushBody)
    h rfl (Source.push_def link) hd phase space trivial).trans ?_
  have test := (h.inside (arg := .val "d6" x) (by simp only [Method.Arg.distinct]; decide)).full (p := p)
  rw [rep.count,rep.capacity,full,beq_self_eq_true] at test
  exact reject (ss := Source.pushBody.tail) "14:35" test

theorem pop_empty (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n []) (target : Slot m a c j .int .live (.num y))
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i popName order :: k) stack m)
      (.live k (.num 0 :: vs) (retired m 1)) := by
  refine (start (arg := .ref "d7" a) (result := .bool) (ss := Source.popBody)
    h rfl (Source.pop_def link) hd phase space ⟨c,target.element⟩).trans ?_
  have test := (h.inside (arg := .ref "d7" a) (by simp only [Method.Arg.distinct]; decide)).empty (p := p)
  rw [rep.count] at test
  exact reject (ss := Source.popBody.tail) "21:28" test

theorem push_success (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n xs) (limit : n ≤ 1073741824) (room : xs.length < n)
    (cell : Slot m (s.cell (slot q.capacity q.head q.count)) b g .int .live (.num y))
    (scalar : b.elements = none)
    (hd : gather order stack = ([.ptr s.loc,.num x],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live k (.num 1 :: vs) (pushAfter m s q b x)) := by
  let arg := Method.Arg.val "d6" x
  have name : arg.distinct := by simp only [arg,Method.Arg.distinct]; decide
  refine (start (arg := arg) (result := .bool) (ss := Source.pushBody)
    h rfl (Source.push_def link) hd phase space trivial).trans ?_
  have inside := h.inside name
  have test := inside.full (p := p)
  rw [rep.count,rep.capacity,beq_eq_false_iff_ne.mpr (by omega)] at test
  have first := inside.fillCell (p := p) rep limit room (x := x)
    (Method.val h.runtime) (Method.slot cell) scalar
  have filled := h.filled b x
  have next := (filled.inside name).increase (p := p) rep limit room
  unfold fill at first
  rw [Method.put_body cell] at first
  unfold store at next
  rw [Method.put_body (filled.fields .count)] at next
  refine (proceed "14:35" test _ _).trans ((first _ _).trans ((next _ _).trans ?_))
  exact accept

theorem pop_success (link : Header.Linked library p) (h : Ready m s q)
    (rep : Represents q n (x :: xs)) (limit : n ≤ 1073741824)
    (cell : Slot m (s.cell q.head) b g .int .live (.num x)) (scalar : b.elements = none)
    (target : Slot m a c j .int .live (.num y)) (outside : s.outside a)
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i popName order :: k) stack m)
      (.live k (.num 1 :: vs) (popAfter m s q a c x)) := by
  let arg := Method.Arg.ref "d7" a
  have name : arg.distinct := by simp only [arg,Method.Arg.distinct]; decide
  refine (start (arg := arg) (result := .bool) (ss := Source.popBody)
    h rfl (Source.pop_def link) hd phase space ⟨c,target.element⟩).trans ?_
  have inside := h.inside name
  have test := inside.empty (p := p)
  rw [rep.count,beq_eq_false_iff_ne.mpr (by simp; omega)] at test
  have first := inside.copy (p := p) Method.ref (Method.slot target) (Method.slot cell) scalar
  have copied := h.frame outside c (.num x)
  have second := (copied.inside name).advance (p := p) rep limit (by simp)
  have third := (copied.advanced.inside name).decrease (p := p) rep limit (by simp)
  rw [Method.put_body target] at first
  unfold store at second third
  rw [Method.put_body (copied.fields .head)] at second
  have cnt := copied.advanced.fields .count
  unfold store at cnt
  rw [Method.put_body cnt] at third
  refine (proceed "21:28" test _ _).trans ((first _ _).trans
    ((second _ _).trans ((third _ _).trans ?_)))
  exact accept

end Theseus.Library.Queue
