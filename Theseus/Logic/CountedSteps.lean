import Theseus.Logic.Arguments
import Theseus.Logic.ManyMemory
import Theseus.Logic.ManyRules

/-! Steps shared by counted reference loops. Syntax metadata is a
parameter. The step proofs cover arbitrary continuations. -/
namespace Theseus.Logic
namespace ManyProof

namespace Source
variable (d : Source)

def info (pos : String) (cat : Cat := .prvalue) (ty : Ty := .int) : Info :=
  ⟨ty, cat, pos⟩

def readInt (pos name : String) : Expr :=
  .cast (Source.info pos) "LValueToRValue" (.var (Source.info pos .lvalue) name)

def cmp : Expr :=
  .binary (Source.info d.loc.test .prvalue .bool) ">"
    (Source.readInt d.loc.test d.cid) (.lit (Source.info d.loc.zero) 0)

def call : Expr := .call (Source.info d.loc.call) d.callee [.var (Source.info d.loc.arg .lvalue) d.xid]

def dec : Expr :=
  .unary (Source.info d.loc.dec .lvalue) "--" false (.var (Source.info d.loc.count .lvalue) d.cid)

def body : Stmt := .block [.eval d.call, .eval d.dec]
def loop : Stmt := .loop d.cmp d.body .skip true

def after (k : Code) : Code :=
  .exec (.ret (some (Source.readInt d.loc.ret d.xid))) :: .leave :: .endCall d.fn .int :: k

def func : Func :=
  ⟨d.fn,[⟨d.xid,.int,true⟩,⟨d.cid,.int,false⟩],.int,
   .block [d.loop,.ret (some (Source.readInt d.loc.ret d.xid))],false⟩

def Matches (p : Program) : Prop :=
  p.funcs.find? (·.name == d.fn) = some d.func

end Source

namespace Caller
variable {p : Program} {d : Source} (f : Caller d) (k : Code) (vs : Stack)

theorem enter (defn : d.Matches p) (i : Info) (order : List Nat) (args : Stack)
    (hd : gather order args = ([.loc f.a, .num f.count], vs)) :
    To p (.live (.invoke i d.fn order :: k) args f.m)
      (.live (.exec d.loop :: d.after k) vs (f.atLoop f.n f.count)) := by
  let head := State.live (.exec (.block [d.loop,.ret (some (Source.readInt d.loc.ret d.xid))]) ::
    .endCall d.fn .int :: k) vs
    ⟨f.m.blocks.push (some (countBlock f.count)), f.params :: f.m.scopes⟩
  refine To.step (u := head) ?_ rfl ?_
  · change [(dispatch p (.invoke i d.fn order) k args f.m).2] = [head]
    unfold Source.Matches at defn
    have hm : isMethod p d.fn = false := by
      simp [isMethod, d.direct, defn, Source.func, d.plain]
    simp only [dispatch, d.direct, Bool.false_eq_true, ite_false, invoke, hd, hm]
    have notConstant : f.m.inConstant = false := by
      simp [Memory.inConstant, f.has.runtime]
    have reference : f.m.enter.element f.a = .ok f.b := f.has.element
    have room : ¬ f.m.blocks.size ≥ 2^31 := Nat.not_le.mpr f.room
    have first : bindParam f.m.enter ⟨d.xid,.int,true⟩ (.loc f.a) =
        .ok ⟨f.m.blocks, {names := [(d.xid,f.a)]} :: f.m.scopes⟩ := by
      simp [bindParam, Memory.bind, reference, Bind.bind, Except.bind]
      rfl
    have second : bindParam ⟨f.m.blocks, {names := [(d.xid,f.a)]} :: f.m.scopes⟩
        ⟨d.cid,.int,false⟩ (.num f.count) =
        .ok ⟨f.m.blocks.push (some (countBlock f.count)), f.params :: f.m.scopes⟩ := by
      simp [bindParam, Memory.bind, Memory.reserve, room, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rfl
    simp [enterFunction, defn, Source.func, notConstant, d.plain, List.foldlM,
      first, second, Bind.bind, Except.bind, Pure.pure, Except.pure]
    <;> rfl
  · unfold atLoop
    rw [f.original]
    exact Segment.one rfl rfl

theorem lookup_x (z r : Int) : (f.atLoop z r).lookup d.xid = .ok (.loc f.a) := by
  simp [Memory.lookup, atLoop, params, List.findSome?, List.lookup, beq_eq_false_iff_ne.mpr d.different]
  rfl

theorem lookup_x_inner (z r : Int) : (f.atLoop z r).enter.lookup d.xid = .ok (.loc f.a) := by
  simp [Memory.lookup, Memory.enter, atLoop, params, List.findSome?, List.lookup,
    beq_eq_false_iff_ne.mpr d.different]
  rfl

theorem lookup_c (z r : Int) : (f.atLoop z r).lookup d.cid = .ok (.loc f.c) := by
  simp [Memory.lookup, atLoop, params, List.findSome?, List.lookup]
  rfl

theorem lookup_c_inner (z r : Int) : (f.atLoop z r).enter.lookup d.cid = .ok (.loc f.c) := by
  simp [Memory.lookup, Memory.enter, atLoop, params, List.findSome?, List.lookup]
  rfl

theorem test (z r : Int) :
    Eval p d.cmp (f.atLoop z r) (boolean (r > 0)) (f.atLoop z r) := by
  have count : Eval p (Source.readInt d.loc.test d.cid) (f.atLoop z r)
      (.num r) (f.atLoop z r) :=
    Eval.load (Eval.var (f.lookup_c z r)) (f.live_count z r)
  have zero : literal (Source.info d.loc.zero) 0 = .num 0 := by
    change convert .int 0 = _
    rfl
  refine Eval.binary (y := 0) count ?_ rfl rfl rfl rfl
  rw [← zero]
  exact Eval.lit

theorem decrease (z r : Int) (bounds : 0 < r ∧ r ≤ 2147483647) :
    Eval p d.dec (f.atLoop z r).enter (.loc f.c) (f.atLoop z (r-1)).enter := by
  have live : HasInt (f.atLoop z r).enter f.c (countBlock r) r := by
    have h := f.live_count z r
    exact ⟨h.nz, h.idx, h.present, h.ty, h.size, h.live, h.scalar, h.cells, h.runtime⟩
  intro k vs
  refine To.step (u := .live (.eval (.var (Source.info d.loc.count .lvalue) d.cid) ::
    .unary (Source.info d.loc.dec .lvalue) "--" false :: k) vs (f.atLoop z r).enter) rfl rfl ?_
  refine (Eval.var (f.lookup_c_inner z r) _ _).trans ?_
  rw [← f.advance_count z r (r-1)]
  exact To.decrement rfl live.modifiable live.load bounds (live.write _)

theorem returnToCaller (z : Int) :
    To p (.live (d.after k) vs (f.atLoop z 0))
      (.live k (.num z :: vs) (manyOut f.m f.a f.b z)) := by
  have read : Eval p (Source.readInt d.loc.ret d.xid) (f.atLoop z 0)
      (.num z) (f.atLoop z 0) := Eval.load (Eval.var (f.lookup_x z 0)) (f.live_x z 0)
  unfold Source.after
  refine (To.ret read).trans ?_
  change To p (.live (.leave :: .jump .ret :: .endCall d.fn .int :: k)
    (.num z :: vs) (f.atLoop z 0)) _
  refine (To.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.num z :: vs) (f.atLoop z 0).leave) rfl rfl ?_
  rw [← f.retire_count z 0]
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  apply To.leave
  unfold Memory.actions
  simp [atLoop, Memory.leave, params, empty]

end Caller
end ManyProof
end Theseus.Logic
