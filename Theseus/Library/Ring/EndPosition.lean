import Theseus.Library.Ring.EndSource

/-! The temporary begins at zero or one-past. Only back changes that
position, before any read. All writes are confined to the temporary. -/
namespace Theseus.Library.Ring.End
open Logic Logic.Indexed Circular

variable {p : Program} {b : Block} {s : Site} {q : Buffer Int} {m : Memory}
  {k : Code} {vs : Stack} {e : End} {a : Addr} {n : Nat}

def made (e : End) (m : Memory) (a : Addr) (n : Nat) :=
  (e.created m).after a (e.dest.index n)

def positioned (m : Memory) (a : Addr) (n : Nat) : End → Memory
  | .front => End.front.made m a n
  | .back =>
    let f := End.back.created m
    Method.padded (Cursor.updated (End.back.made m a n) f.site (f.indexAt n true) (n-1)) 1

theorem nonzero (r : Readable s m q b) : m.blocks.size ≠ 0 := by
  have bound := (Array.getElem?_eq_some_iff.mp r.receiver.present).choose
  omega

theorem start_cursor (e : End) (r : Readable s m q b) :
    let f := e.created m
    Cursor f.site (e.made m s.loc q.count) s.loc (e.dest.index q.count)
      (f.rootBlock .live) (f.indexAt (e.dest.index q.count) true) :=
  IteratorResult.cursor (nonzero r) r.receiver.runtime

theorem moved (e : End) (r : Readable s m q b) :
    let f := e.created m
    Changes (e.made m s.loc q.count) (e.positioned m s.loc q.count) e.extra f.owns := by
  cases e with
  | front => exact Changes.refl _ _
  | back =>
    let f := End.back.created m
    have h := End.back.start_cursor r
    exact (Changes.write (W := f.owns) h.position (.num (q.count-1 : Nat))
      (.inr (.inl rfl))).trans (Changes.holes _ 1 _)

theorem position (e : End) (r : Readable s m q b) :
    let f := e.created m
    ∃ c, Cursor f.site (e.positioned m s.loc q.count) s.loc (e.index q.count)
      (f.rootBlock .live) c := by
  cases e with
  | front => exact ⟨_,End.front.start_cursor r⟩
  | back => exact ⟨_,((End.back.start_cursor r).moved (q.count-1)).pad 1⟩

theorem untouched (e : End) (r : Readable s m q b) :
    Readable s (e.positioned m s.loc q.count) q b := by
  let f := e.created m
  have change := e.moved r
  have made := f.after_constructed s.loc (e.dest.index q.count)
  apply r.transport
  · intro j lt
    change j < f.bs.size at lt
    have ne : ¬ f.owns j := fun h => (Nat.not_lt_of_le (IteratorResult.fresh h)) lt
    exact (change.same j (by change j < (f.after _ _).blocks.size; rw [made.size]; omega)
      ne).trans (made.prior j lt)
  · exact change.runtime (IteratorResult.after_runtime r.receiver.runtime)

theorem size (e : End) (m : Memory) (a : Addr) (n : Nat) :
    (e.positioned m a n).blocks.size = m.blocks.size + e.dest.cost + e.extra := by
  cases e with
  | front => exact (End.front.created m).after_size a _
  | back =>
    simp only [positioned,Method.padded_size,Cursor.updated,put,Array.size_setIfInBounds,
      made,IteratorResult.after_size]
    rfl

abbrev body (s : Site) (m : Memory) := Method.body ringName s.loc .none m

theorem body_size (s : Site) (m : Memory) :
    (body s m).blocks.size = m.blocks.size+1 := by
  simp [body,Method.body,Memory.enter,Method.frame_size,Method.Arg.cost]

theorem self (r : Readable s m q b) (site : String) :
    let mid := (body s m).enter
    Eval p (Source.address site) mid (.ptr s.loc) mid := by
  intro mid
  have inBody : Readable s (body s m) q b := r.inside (arg := .none) (n := 0)
  have inside : Readable s mid q b := inBody.transport (fun _ _ => rfl) inBody.receiver.runtime
  have h : Slot mid ⟨m.blocks.size,0⟩ (Method.self ringName s.loc) 0 (.ptr (.record ringName))
      .live (.ptr s.loc) :=
    ⟨nonzero r,by simp [mid,body,Method.frame,Memory.enter,Method.Arg.attach],
      Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,r.receiver.runtime⟩
  apply Object.addressOf (Eval.dereference (eval_read (Eval.var rfl) h (by intro eq; cases eq))
    inside.receiver.designate)
  simp [Memory.address,inside.receiver.element,inside.direct,Bind.bind,Except.bind,Pure.pure,
    Except.pure]

theorem temp_eval (e : End) (link : Header.Linked library p) (r : Readable s m q b)
    (phase : Object.Ordinary k) (space : m.blocks.size + e.cost ≤ 2^31) :
    let mid := body s m
    let f := e.created mid
    To p (.live (.eval e.temp :: k) vs mid.enter)
      (.live k (.loc f.site.loc :: vs) (e.made mid s.loc q.count)) := by
  intro mid f
  have inside : Readable s f.before q b := r.inside (arg := .none) (n := 0)
  have tmp : ∀ id, f.dest ≠ .named id := by
    intro id
    simp only [f,created]
    cases e <;> intro eq <;> cases eq
  refine IteratorResult.temporary_eval link inside tmp (self r e.tempSite) phase ?_
  rw [e.cost_eq] at space
  change mid.blocks.size + e.dest.cost ≤ 2^31
  rw [show mid.blocks.size = m.blocks.size + 1 from body_size _ _]
  omega


theorem operand_eval (e : End) (link : Header.Linked library p) (r : Readable s m q b)
    (positive : 0 < q.count) (limit : q.count ≤ 2^32)
    (phase : Object.Ordinary k) (space : m.blocks.size + e.cost ≤ 2^31) :
    let mid := body s m
    let f := e.created mid
    To p (.live (.eval e.operand :: k) vs mid.enter)
      (.live k (.loc f.site.loc :: vs) (e.positioned mid s.loc q.count)) := by
  intro mid f
  have inside : Readable s mid q b := r.inside (arg := .none) (n := 0)
  cases e with
  | front => exact temp_eval .front link r phase space
  | back =>
    have h := End.back.start_cursor inside
    let t := End.back.created mid
    let made := End.back.made mid s.loc q.count
    let i := Source.info "609:18" (.record iteratorName) .lvalue
    let ptr := Source.info "609:18" (.ptr (.record iteratorName))
    let invoke := Instr.invoke i Direction.backward.name [0] :: k
    let tail := Instr.unary ptr "&" false :: invoke
    have ok : made.address (.loc t.site.loc) = .ok (.ptr t.site.loc) := by
      change (End.back.made mid s.loc q.count).address (.loc (End.back.created mid).site.loc) = _
      simp [Memory.address,h.receiver.element,h.direct,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rfl
    have room : made.blocks.size + 1 ≤ 2^31 := by
      have size : made.blocks.size = mid.blocks.size + 8 := t.after_size _ _
      have parent : mid.blocks.size = m.blocks.size + 1 := body_size _ _
      change m.blocks.size + 20 ≤ 2^31 at space
      omega
    refine Arguments.call1.trans ?_
    refine To.step (u := .live (.eval End.back.temp :: tail) vs mid.enter) rfl rfl ?_
    refine (End.back.temp_eval (k := tail) link r (fun m v => phase m v) space).trans ?_
    refine To.step (u := .live invoke (.ptr t.site.loc :: vs) made) ?_ rfl ?_
    · change [applyUnary ptr "&" false invoke (.loc t.site.loc :: vs) made] = _
      simp [applyUnary,unaryOp,ok,pop,Bind.bind,Except.bind,Pure.pure,Except.pure]
      rfl
    exact h.move (d := .backward) (count := q.count) link ⟨positive,Nat.le_refl _⟩ limit
      rfl phase room

theorem receiver_eval (e : End) (link : Header.Linked library p) (r : Readable s m q b)
    (positive : 0 < q.count) (limit : q.count ≤ 2^32)
    (phase : Object.Ordinary k) (space : m.blocks.size + e.cost ≤ 2^31) :
    let mid := body s m
    let f := e.created mid
    To p (.live (.eval e.receiver :: k) vs mid.enter)
      (.live k (.ptr f.site.loc :: vs) (e.positioned mid s.loc q.count)) := by
  intro mid f
  have inside : Readable s mid q b := r.inside (arg := .none) (n := 0)
  obtain ⟨_,h⟩ := e.position inside
  let out := e.positioned mid s.loc q.count
  let ptr := Source.info e.site (.ptr (.record iteratorName))
  let cv := Source.info e.atResult (.record iteratorName) .lvalue
  let addr := Instr.unary ptr "&" false :: k
  let tail := Instr.cast cv "NoOp" :: addr
  have ok : out.address (.loc f.site.loc) = .ok (.ptr f.site.loc) := by
    simp [out,f,Memory.address,h.receiver.element,h.direct,Bind.bind,Except.bind,Pure.pure,Except.pure]
  refine To.step (u := .live (.eval (.cast cv "NoOp" e.operand) :: addr) vs mid.enter) rfl rfl ?_
  refine To.step (u := .live (.eval e.operand :: tail) vs mid.enter) rfl rfl ?_
  refine (e.operand_eval (k := tail) link r positive limit (fun m v => phase m v) space).trans ?_
  refine To.step (u := .live addr (.loc f.site.loc :: vs) out) rfl rfl ?_
  refine Segment.one ?_ rfl
  change [applyUnary ptr "&" false k (.loc f.site.loc :: vs) out] = _
  simp [applyUnary,unaryOp,ok,pop,Bind.bind,Except.bind,Pure.pure,Except.pure]
  rfl

end Theseus.Library.Ring.End
