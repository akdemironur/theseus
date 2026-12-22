import ResidualDispatch

/-! Invoke through the four dynamic paths of the same table.
    The common T/F branch rules are independent of the queue update. -/
namespace ResidualCases.QueueTable
open Theseus Library Library.Queue Library.Circular Logic Logic.Indexed Framework

variable {p : Program} {m : Memory} {s : Queue.Site} {q : Buffer Int}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  {arg : Method.Arg} {fn : String} {ss : List Stmt} {e : Expr} {no yes : String}

theorem beginCall (ready : Ready m s q) (plain : isVirtual fn = false)
    (source : p.funcs.find? (·.name == fn) =
      some ⟨fn,Source.receiver :: arg.params,.bool,.seq [.block ss],false⟩)
    (hd : gather order stack = (.ptr s.loc :: arg.values,vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + arg.cost ≤ 2^31) (valid : arg.valid m) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (ss.map Instr.exec ++ exitCode fn .bool k) vs (localMem s arg m)) := by
  have l := ready.layout
  refine (Method.enter (arg := arg) (cls := cls) (code := .seq [.block ss]) plain source
    phase ready.runtime space valid l.mostDerived l.checkCall l.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

/-- Return through the common caller edge. The method argument determines
    the exact number of slots to retire, even on immediate refusal. -/
theorem leaveCall {v : Value} :
    To p (.live (.jump .ret :: exitCode fn .bool k) (v :: vs) (localMem s arg m))
      (.live k (v :: vs) (retired m arg.cost)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (v :: vs) (Method.frame cls s.loc arg m)) rfl rfl ?_
  exact Method.leave

/-- Both operations have a short refusal path. Skip every remaining
    statement after the early return, regardless of its length. -/
theorem Edges.refuse (d : Edges p e no yes)
    (guard : Eval p e (localMem s arg m) (.num 1) (localMem s arg m)) :
    To p (.live (.exec (Source.reject e no) :: ss.map Instr.exec ++ exitCode fn .bool k)
        vs (localMem s arg m))
      (.live k (.num 0 :: vs) (retired m arg.cost)) := by
  let tail := ss.map Instr.exec ++ exitCode fn .bool k
  have cut : unwind .ret tail = .leave :: .jump .ret :: .endCall fn .bool :: k := by
    unfold tail
    induction ss with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine (d.guard tail vs _).trans ((guard _ _).trans ((To.choose (b := true) rfl).trans ?_))
  refine (d.early tail vs _).trans ((Arguments.ret Eval.lit).trans ?_)
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: .jump .ret :: .endCall fn .bool :: k)
    (.num 0 :: vs) (localMem s arg m)) ?_ rfl ?_
  · change [State.live (unwind .ret tail) (.num 0 :: vs) (localMem s arg m)] = _
    rw [cut]
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.num 0 :: vs)
    (Method.frame cls s.loc arg m)) rfl rfl ?_
  exact Method.leave

theorem Edges.passGuard (d : Edges p e no yes) (guard : Eval p e m (.num 0) m) :
    Exec p (Source.reject e no) m m := by
  intro k vs
  exact (d.guard k vs m).trans ((guard _ _).trans ((To.choose (b := false) rfl).trans
    (d.pass k vs m)))

theorem Edges.accept (d : Edges p e no yes) :
    To p (.live (.exec (Source.retBool yes 1) :: exitCode fn .bool k) vs (localMem s arg m))
      (.live k (.num 1 :: vs) (retired m arg.cost)) := by
  refine (d.done (exitCode fn .bool k) vs _).trans ?_
  exact (Eval.lit _ _).trans leaveCall

variable {n g j : Nat} {xs : List Int} {x y : Int} {a : Addr} {b c : Block}
  (link : Header.Linked library p) (d : Controls p)

include link d

theorem pushFull (h : Ready m s q) (rep : Represents q n xs) (full : xs.length = n)
    (hd : gather order stack = ([.ptr s.loc,.num x],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live k (.num 0 :: vs) (retired m 2)) := by
  refine (beginCall (arg := .val "d6" x) (ss := Source.pushBody)
    h rfl (Source.push_def link) hd phase space trivial).trans ?_
  have test := (h.inside (arg := .val "d6" x)
    (by simp only [Method.Arg.distinct]; decide)).full (p := p)
  rw [rep.count,rep.capacity,full,beq_self_eq_true] at test
  exact d.push.refuse (ss := Source.pushBody.tail) test

theorem popEmpty (h : Ready m s q) (rep : Represents q n [])
    (target : Slot m a c j .int .live (.num y))
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i popName order :: k) stack m)
      (.live k (.num 0 :: vs) (retired m 1)) := by
  refine (beginCall (arg := .ref "d7" a) (ss := Source.popBody)
    h rfl (Source.pop_def link) hd phase space ⟨c,target.element⟩).trans ?_
  have test := (h.inside (arg := .ref "d7" a)
    (by simp only [Method.Arg.distinct]; decide)).empty (p := p)
  rw [rep.count] at test
  exact d.pop.refuse (ss := Source.popBody.tail) test

theorem pushSuccess (h : Ready m s q)
    (rep : Represents q n xs) (limit : n ≤ 1073741824) (room : xs.length < n)
    (cell : Slot m (s.cell (slot q.capacity q.head q.count)) b g .int .live (.num y))
    (scalar : b.elements = none)
    (hd : gather order stack = ([.ptr s.loc,.num x],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i pushName order :: k) stack m)
      (.live k (.num 1 :: vs) (pushAfter m s q b x)) := by
  let arg := Method.Arg.val "d6" x
  have name : arg.distinct := by simp only [arg,Method.Arg.distinct]; decide
  refine (beginCall (arg := arg) (ss := Source.pushBody)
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
  refine (d.push.passGuard test _ _).trans ((first _ _).trans ((next _ _).trans ?_))
  exact d.push.accept

theorem popSuccess (h : Ready m s q) (rep : Represents q n (x :: xs))
    (limit : n ≤ 1073741824)
    (cell : Slot m (s.cell q.head) b g .int .live (.num x)) (scalar : b.elements = none)
    (target : Slot m a c j .int .live (.num y)) (outside : s.outside a)
    (hd : gather order stack = ([.ptr s.loc,.loc a],vs)) (phase : Object.Ordinary k)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i popName order :: k) stack m)
      (.live k (.num 1 :: vs) (popAfter m s q a c x)) := by
  let arg := Method.Arg.ref "d7" a
  have name : arg.distinct := by simp only [arg,Method.Arg.distinct]; decide
  refine (beginCall (arg := arg) (ss := Source.popBody)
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
  refine (d.pop.passGuard test _ _).trans ((first _ _).trans
    ((second _ _).trans ((third _ _).trans ?_)))
  exact d.pop.accept

#print axioms pushFull
#print axioms popEmpty
#print axioms pushSuccess
#print axioms popSuccess

end ResidualCases.QueueTable
