import Theseus.Logic.IndexedRules

/-! Assignment after a side-effecting right operand. The location and
permission are checked in the resulting store. A throwing right operand
can instead unwind without evaluating the left operand. -/
namespace Theseus.Logic.Indexed

variable {p : Program} {m out : Memory} {a : Addr} {b : Block} {t : Ty}
  {i : Info} {g : Nat} {v w : Value} {l r : Expr} {k : Code} {vs : Stack}

theorem finish_assign (lhs : Eval p l out (.loc a) out) (slot : Slot out a b g t .live w) :
    To p (.live (.eval l :: .binary i "=" true :: k) (v :: vs) out)
      (.live k (.loc a :: vs) (put out a b v)) := by
  refine (lhs _ _).trans (Segment.one ?_ rfl)
  change [applyBinary i "=" true k (.loc a :: v :: vs) out] = _
  have ok : binaryOp out i.ty "=" (.loc a) v = .ok (put out a b v, .loc a) := by
    simp [binaryOp,show isAssign "=" = true by rfl,slot.modifiable,slot.write,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyBinary,operands,ok]

theorem assign_after (rhs : Eval p r m v out) (lhs : Eval p l out (.loc a) out)
    (slot : Slot out a b g t .live w) : Eval p (.binary i "=" l r) m (.loc a) (put out a b v) := by
  intro k vs
  refine To.step (u := .live (.eval r :: .eval l :: .binary i "=" true :: k) vs m) rfl rfl ?_
  exact (rhs _ _).trans (finish_assign lhs slot)

end Theseus.Logic.Indexed
