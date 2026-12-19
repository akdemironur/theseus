import Theseus.Applications.Seek.Sites
import Theseus.Library.Search.CursorState

/-! Cursor operators use the same array position rules as raw pointers.
Dereference returns a glvalue, increment returns the original cursor by
reference and equality leaves both cursors unchanged. -/
namespace Theseus.Applications.Seek.Operators
open Library Library.Search Framework
open Logic Logic.Iter Logic.Indexed

variable {p : Program} {m : Memory} {d : Template} {δ : Symbols}
  {s u : CursorSite} {b c z y : Block} {pos stop : Position} {arg : Method.Arg}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  {result : Ty} {fn : String} {v : Value} {ss : List Stmt}

private theorem begin (h : CursorAt m d s pos b c)
    (plain : isVirtual fn = false)
    (defn : p.funcs.find? (·.name == fn) =
      some ⟨fn,Source.receiver d :: arg.params,result,.seq [.block ss],false⟩)
    (hd : gather order stack = (.ptr s.loc :: arg.values,vs))
    (phase : Object.Ordinary k) (room : m.blocks.size + arg.cost ≤ 2^31)
    (valid : arg.valid m) :
    To p (.live (.invoke i fn order :: k) stack m)
      (.live (ss.map Instr.exec ++ .leave :: .endCall fn result :: k) vs
        (Method.body d.cls s.loc arg m)) := by
  refine (Method.enter (arg := arg) (cls := d.cls) (code := .seq [.block ss])
    plain defn phase h.object.runtime room valid h.object.mostDerived
    (h.object.checkCall (.inl h.live)) h.object.recordName hd).trans ?_
  exact Arguments.seq.trans Arguments.block

private theorem finish :
    To p (.live (.jump .ret :: .leave :: .endCall fn result :: k) (v::vs)
        (Method.body d.cls s.loc arg m))
      (.live k (v::vs) (Method.padded m arg.cost)) := by
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (v::vs) (Method.frame d.cls s.loc arg m))
    rfl rfl Method.leave

variable [labels : Labels]

theorem dereference (checked : MatchesAt p d δ) (h : CursorAt m d s pos b c)
    (span : Span m pos stop) (more : pos.index < stop.index) :
    Method.Observation p m s.loc d.opRead .none (.loc pos.addr) := by
  intro i order args vs k hd phase room
  let e := Sites.remap labels.site (Source.derefExpr d)
  refine (begin (arg := .none) (result := d.elem) (ss := [Source.ret e])
    h d.read_direct checked.read hd phase room trivial).trans ?_
  have inside := span_body (d := d) (a := s.loc) (arg := .none) span
  have input : Eval p (cpp_select% (Part.operand e 0)) (Method.body d.cls s.loc .none m)
      (.ptr pos.addr) (Method.body d.cls s.loc .none m) :=
    eval_read (Eval.member (h.object.self trivial) h.inside.member) (Method.slot h.pointer)
      (by intro eq; cases eq)
  exact (Arguments.ret (inside.dereference more input)).trans finish

theorem equal (checked : MatchesAt p d δ) (h : CursorAt m d s pos b c)
    (other : CursorAt m d u stop z y) (owner : pos.owner = stop.owner)
    (left : Iter.Valid m pos) (right : Iter.Valid m stop) :
    Method.Observation p m s.loc d.opEq (.record δ.equal d.cls u.loc)
      (boolean (pos.index == stop.index)) := by
  intro i order args vs k hd phase room
  let arg := Method.Arg.record δ.equal d.cls u.loc
  let mid := Method.body d.cls s.loc arg m
  let e := Sites.remap labels.site (Source.equalExpr d δ.equal)
  refine (begin (arg := arg) (result := .bool) (ss := [Source.ret e])
    h d.eq_direct checked.eq hd phase room ⟨z,other.object.element⟩).trans ?_
  have lhs : Eval p (cpp_select% (Part.operand e 0)) mid (.ptr pos.addr) mid :=
    eval_read (Eval.member (h.object.self checked.shape.equal) h.inside.member) (Method.slot h.pointer)
      (by intro eq; cases eq)
  have rhs : Eval p (cpp_select% (Part.operand e 1)) mid (.ptr stop.addr) mid :=
    eval_read (Eval.member (Eval.var CursorAt.lookup) other.inside.member) (Method.slot other.pointer)
      (by intro eq; cases eq)
  have live : Live mid pos.owner :=
    left.live.transport (Method.prior left.live.bound) (Method.runtime left.live.runtime)
  have eq : stop.addr = pos.owner.addr stop.index := congrArg (fun a => a.addr stop.index) owner.symm
  rw [eq] at rhs
  refine (Arguments.ret (live.eq left.bound (owner.symm ▸ right.bound) rfl
    (fun _ _ => rfl) lhs rhs)).trans finish

theorem increment (checked : MatchesAt p d δ) (h : CursorAt m d s pos b c)
    (span : Span m pos stop) (more : pos.index < stop.index)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (phase : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i d.opInc order :: k) stack m)
      (.live k (.loc s.loc :: vs) (Method.padded (put m s.field c (.ptr pos.next.addr)) 1)) := by
  let e := Sites.remap labels.site (Source.incrementExpr d)
  let tail := cpp_select% (Part.statement (Sites.function labels.site (Source.increment d)).body 1)
  refine (begin (arg := .none) (result := d.cursorTy) (ss := [.eval e,tail])
    h d.inc_direct checked.inc hd phase room trivial).trans ?_
  have inside := span_body (d := d) (a := s.loc) (arg := .none) span
  have cell : Slot m s.field c s.generation (.ptr pos.owner.ty) .live (.ptr pos.addr) := by
    rw [h.scalar]
    exact h.pointer
  have field : Eval p (cpp_select% (Part.operand e 0)) (Method.body d.cls s.loc .none m)
      (.loc s.field) (Method.body d.cls s.loc .none m) :=
    Eval.member (h.object.self trivial) h.inside.member
  have advance := (inside.increment (prog := p) (info := e.info) more field (Method.slot cell)).1
  rw [Method.put_body cell] at advance
  refine (Exec.discard advance _ _).trans ?_
  exact (Arguments.ret (h.advance.object.self (arg := .none) trivial)).trans finish

omit labels in
theorem compare_expr {lhs rhs : Expr} {x y : Addr} {out : Memory}
    (self : Eval p lhs m (.ptr x) m) (other : Eval p rhs m (.loc y) m)
    (invoke : ∀ order stack, gather order stack = ([.ptr x,.loc y],vs) →
      To p (.live (.invoke i fn order :: k) stack m) (.live k (v::vs) out)) :
    To p (.live (.eval (.call i fn [lhs,rhs]) :: k) vs m) (.live k (v::vs) out) :=
  Arguments.call2 (C := fun s => To p s (.live k (v::vs) out))
    (fun _ _ step tail => step.trans tail)
    (Segment.next (w := []) (v := []) (fun _ _ => rfl)) self other invoke

omit labels in
private theorem negate {x y : Nat} :
    To p (.live (.unary i "!" false :: k) (boolean (x == y) :: vs) m)
      (.live k (boolean (x != y) :: vs) m) := by
  have op : unaryOp m i.ty "!" false (boolean (x == y)) =
      .ok (m,boolean (x != y)) := by
    change unaryOp m i.ty "!" false (boolean (x == y)) = .ok (m,boolean (!(x == y)))
    cases x == y <;> rfl
  refine Segment.one ?_ rfl
  change [applyUnary i "!" false k (boolean (x == y) :: vs) m] = _
  simp [applyUnary,pop,checked,op,Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem unequal (checked : MatchesAt p d δ) (h : CursorAt m d s pos b c)
    (other : CursorAt m d u stop z y) (owner : pos.owner = stop.owner)
    (left : Iter.Valid m pos) (right : Iter.Valid m stop)
    (hd : gather order stack = ([.ptr s.loc,.loc u.loc],vs))
    (phase : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i d.opNe order :: k) stack m)
      (.live k (boolean (pos.index != stop.index) :: vs) (Method.padded m 2)) := by
  let arg := Method.Arg.record δ.unequal d.cls u.loc
  let mid := Method.body d.cls s.loc arg m
  let e := Sites.remap labels.site (Source.unequalExpr d δ.unequal)
  refine (begin (arg := arg) (result := .bool)
    (ss := [Source.ret e]) h d.ne_direct checked.ne hd phase
    (by change m.blocks.size + 1 ≤ 2^31; omega) ⟨z,other.object.element⟩).trans ?_
  let tail := Instr.jump .ret :: .leave :: .endCall d.opNe .bool :: k
  let check := Instr.unary e.info "!" false :: tail
  refine To.step (u := .live (.eval e :: tail) vs mid) rfl rfl ?_
  let expr := cpp_select% (Part.operand e 0)
  let lhs := cpp_select% (Part.operand expr 0)
  let rhs := cpp_select% (Part.operand expr 1)
  refine To.step (u := .live (.eval expr :: check) vs mid) rfl rfl ?_
  have receiver : Eval p lhs mid (.ptr s.loc) mid :=
    Object.addressOf (h.object.self (arg := arg) checked.shape.unequal) h.object.inside.address
  have ref : Eval p rhs mid (.loc u.loc) mid := Eval.var CursorAt.lookup
  have prep : ∀ {q : Position}, Iter.Valid m q → Iter.Valid mid q :=
    fun ok => ⟨ok.live.transport (Method.prior ok.live.bound)
      (Method.runtime ok.live.runtime),ok.bound⟩
  have eq := equal (m := mid) checked h.inside other.inside owner (prep left) (prep right)
  have size : mid.blocks.size = m.blocks.size + 1 :=
    Method.frame_size (cls := d.cls) (a := s.loc) (arg := arg)
  refine (compare_expr receiver ref (k := check) (vs := vs) (i := expr.info)
    (fn := d.opEq) (v := boolean (pos.index == stop.index)) (out := Method.padded mid 1)
    (fun order args gather => eq _ order args _ _ gather phase
      (by change mid.blocks.size + 1 ≤ 2^31; omega))).trans ?_
  refine (negate (x := pos.index) (y := stop.index)).trans ?_
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (boolean (pos.index != stop.index)::vs)
    (Method.padded (Method.frame d.cls s.loc arg m) 1)) rfl rfl ?_
  exact Method.leave_padded rfl 1

end Theseus.Applications.Seek.Operators
