import Theseus.Library.Mini.ClientEffect
import Theseus.Library.Reverse.ClientArray

/-! Open expressions for receivers, source references and integer
arguments. Names survive introduction of the saved pointer. -/
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed

variable {c : Views} {g : File} {d : Owners} {z : Option Saved} {q : State}
  {m : Memory} {p : Program} {a : Input} {s : String} {n : Int}

theorem literal (fits : Fits n) : Eval p (lit s n) m (.num n) m := by
  rw [← Automatic.Site.literal_int s fits]
  exact Eval.lit

theorem negative {pos : String} : Eval p (disable s pos) m (.num (-1)) m := by
  have one : Eval p (lit pos 1) m (.num 1) m := literal (by unfold Fits; decide)
  intro k vs
  refine To.step (u := .live (.eval (lit pos 1) :: .unary (value .int s) "-" false :: k) vs m)
    rfl rfl ((one _ _).trans (Segment.one ?_ rfl))
  change [applyUnary (value .int s) "-" false k (.num 1 :: vs) m] = _
  simp [applyUnary,unaryOp,pop,checked,value,arithmetic_int (n := -1) (by unfold Fits; decide),
    Bind.bind,Except.bind,Pure.pure,Except.pure]

theorem Frame.names (h : Frame c g d z q m) (ok : Valid g a) :
    m.lookup g.vector = .ok (.loc d.site.loc) ∧ m.lookup g.plan = .ok (.loc q.plan.loc) ∧
    m.lookup g.lhs = .ok (.loc d.first.loc) ∧ m.lookup g.rhs = .ok (.loc d.second.loc) := by
  have ids := ok.distinct
  simp at ids
  have pv := beq_eq_false_iff_ne.mpr ids.1.1
  have px := beq_eq_false_iff_ne.mpr ids.1.2.1
  have py := beq_eq_false_iff_ne.mpr ids.1.2.2.1
  have pk := beq_eq_false_iff_ne.mpr ids.1.2.2.2.1
  have vx := beq_eq_false_iff_ne.mpr ids.2.1.1
  have vy := beq_eq_false_iff_ne.mpr ids.2.1.2.1
  have vk := beq_eq_false_iff_ne.mpr ids.2.1.2.2.1
  have xy := beq_eq_false_iff_ne.mpr ids.2.2.1.1
  have xk := beq_eq_false_iff_ne.mpr ids.2.2.1.2.1
  have yk := beq_eq_false_iff_ne.mpr ids.2.2.2.1.1
  cases z <;> simp [Memory.lookup,h.scopes,Owners.named,Owners.scope,binding,List.lookup,
    h.ids.1,h.ids.2,pv,px,py,pk,vx,vy,vk,xy,xk,yk] <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem Frame.receiver (h : Frame c g d z q m) (ok : Valid g a) :
    Eval p (mutable g.vector s) m (.ptr d.site.loc) m :=
  Object.addressOf (Eval.var (h.names ok).1) (c.v.address h.valid)

theorem Frame.reference (h : Frame c g d z q m) (ok : Valid g a) :
    Eval p (variableAt planTy g.plan s) m (.loc q.plan.loc) m :=
  Eval.var (h.names ok).2.1

theorem Frame.left (h : Frame c g d z q m) (ok : Valid g a) :
    Eval p (external g.lhs s) m (.loc d.first.loc) m :=
  Eval.cast (Eval.var (h.names ok).2.2.1) (by decide) rfl

theorem Frame.right (h : Frame c g d z q m) (ok : Valid g a) :
    Eval p (external g.rhs s) m (.loc d.second.loc) m :=
  Eval.cast (Eval.var (h.names ok).2.2.2) (by decide) rfl

end Theseus.Library.Mini.Caller
