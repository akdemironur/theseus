import Theseus.Library.Search.OperatorCall

/-! Cursor operators use the same array position rules as raw pointers.
Dereference returns a glvalue, increment returns the original cursor by
reference and equality leaves both cursors unchanged. -/
namespace Theseus.Library.Search
open Logic Logic.Iter Logic.Indexed

variable {p : Program} {m : Memory} {d : Template} {δ : Symbols}
  {s u : CursorSite} {b c z y : Block} {pos stop : Position} {arg : Method.Arg}
  {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
  {result : Ty} {fn : String} {v : Value} {ss : List Stmt}

open OperatorCall (begin negate)
alias compare_expr := OperatorCall.compare_expr

theorem dereference (checked : Matches p d δ) (h : CursorAt m d s pos b c)
    (span : Span m pos stop) (more : pos.index < stop.index) :
    Method.Observation p m s.loc d.opRead .none (.loc pos.addr) := by
  intro i order args vs k hd phase room
  refine (begin (arg := .none) (result := d.elem) (ss := [Source.ret (Source.derefExpr d)])
    h d.read_direct checked.read hd phase room trivial).trans ?_
  have inside := span_body (d := d) (a := s.loc) (arg := .none) span
  exact (Arguments.ret (inside.dereference more (h.read (arg := .none) trivial "19:43"))).trans OperatorCall.finish

theorem equal (checked : Matches p d δ) (h : CursorAt m d s pos b c)
    (other : CursorAt m d u stop z y) (owner : pos.owner = stop.owner)
    (left : Iter.Valid m pos) (right : Iter.Valid m stop) :
    Method.Observation p m s.loc d.opEq (.record δ.equal d.cls u.loc)
      (boolean (pos.index == stop.index)) := by
  intro i order args vs k hd phase room
  let arg := Method.Arg.record δ.equal d.cls u.loc
  let mid := Method.body d.cls s.loc arg m
  refine (begin (arg := arg) (result := .bool) (ss := [Source.ret (Source.equalExpr d δ.equal)])
    h d.eq_direct checked.eq hd phase room ⟨z,other.object.element⟩).trans ?_
  have lhs := h.read (p := p) (arg := arg) checked.shape.equal "22:16"
  have rhs := other.read_arg (p := p) (a := s.loc) δ.equal "22:23"
  have live : Live mid pos.owner :=
    left.live.transport (Method.prior left.live.bound) (Method.runtime left.live.runtime)
  have eq : stop.addr = pos.owner.addr stop.index := by rw [Position.addr,owner]
  rw [eq] at rhs
  refine (Arguments.ret (live.eq left.bound (owner.symm ▸ right.bound) rfl
    (fun _ _ => rfl) lhs rhs)).trans OperatorCall.finish

theorem increment (checked : Matches p d δ) (h : CursorAt m d s pos b c)
    (span : Span m pos stop) (more : pos.index < stop.index)
    (hd : gather order stack = ([.ptr s.loc],vs))
    (phase : Object.Ordinary k) (room : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i d.opInc order :: k) stack m)
      (.live k (.loc s.loc :: vs) (Method.padded (put m s.field c (.ptr pos.next.addr)) 1)) := by
  refine (begin (arg := .none) (result := d.cursorTy)
    (ss := [.eval (Source.incrementExpr d),Source.ret (Source.self d "20:40" "20:41")])
    h d.inc_direct checked.inc hd phase room trivial).trans ?_
  have inside := span_body (d := d) (a := s.loc) (arg := .none) span
  have cell : Slot m s.field c s.generation (.ptr pos.owner.ty) .live (.ptr pos.addr) := by
    rw [h.scalar]
    exact h.pointer
  have advance := (inside.increment (prog := p) (info := Source.info "20:26" d.ptr .lvalue)
    more (h.field (arg := .none) trivial "20:28") (Method.slot cell)).1
  rw [Method.put_body cell] at advance
  refine (Exec.discard advance _ _).trans ?_
  exact (Arguments.ret (h.advance.object.self (arg := .none) trivial)).trans OperatorCall.finish

theorem unequal (checked : Matches p d δ) (h : CursorAt m d s pos b c)
    (other : CursorAt m d u stop z y) (owner : pos.owner = stop.owner)
    (left : Iter.Valid m pos) (right : Iter.Valid m stop)
    (hd : gather order stack = ([.ptr s.loc,.loc u.loc],vs))
    (phase : Object.Ordinary k) (room : m.blocks.size + 2 ≤ 2^31) :
    To p (.live (.invoke i d.opNe order :: k) stack m)
      (.live k (boolean (pos.index != stop.index) :: vs) (Method.padded m 2)) := by
  let arg := Method.Arg.record δ.unequal d.cls u.loc
  let mid := Method.body d.cls s.loc arg m
  refine (begin (arg := arg) (result := .bool)
    (ss := [Source.ret (Source.unequalExpr d δ.unequal)]) h d.ne_direct checked.ne hd phase
    (by change m.blocks.size + 1 ≤ 2^31; omega) ⟨z,other.object.element⟩).trans ?_
  let tail := Instr.jump .ret :: .leave :: .endCall d.opNe .bool :: k
  let check := Instr.unary (Source.info "24:55" .bool) "!" false :: tail
  refine To.step (u := .live (.eval (Source.unequalExpr d δ.unequal) :: tail) vs mid) rfl rfl ?_
  let lhs := Source.address d "24:63" (Source.self d "24:57" "24:58")
  let rhs := Source.var "24:66" δ.unequal d.cursorTy
  let expr := Expr.call (Source.info "24:57" .bool) d.opEq [lhs,rhs]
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
  refine (compare_expr receiver ref (k := check) (vs := vs) (i := Source.info "24:57" .bool)
    (fn := d.opEq) (v := boolean (pos.index == stop.index)) (out := Method.padded mid 1)
    (fun order args gather => eq _ order args _ _ gather phase
      (by change mid.blocks.size + 1 ≤ 2^31; omega))).trans ?_
  refine (negate (x := pos.index) (y := stop.index)).trans ?_
  refine (Arguments.jumpScope rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (boolean (pos.index != stop.index)::vs)
    (Method.padded (Method.frame d.cls s.loc arg m) 1)) rfl rfl ?_
  exact Method.leave_padded rfl 1

end Theseus.Library.Search
