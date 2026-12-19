import Theseus.Logic.IndexedRules

/-! Compound assignment reads the left value after computing the right
operand and designating the left slot. The result is the left lvalue.
A checked calculation is required before writing. -/
namespace Theseus.Logic.Indexed

variable {p : Program} {m mid out : Memory} {i : Info} {l r : Expr} {op : String}
  {v w z : Value} {a : Addr} {b : Block} {t : Ty} {g : Nat} {x y : Int}

theorem eval_compound (form : op = "-=" ∨ op = "+=")
    (rhs : Eval p r m v mid) (lhs : Eval p l mid (.loc a) out)
    (slot : Slot out a b g t .live w) (readable : w ≠ .uninit)
    (result : binaryValue out i.ty (op.dropEnd 1).copy w v = .ok z) :
    Eval p (.binary i op l r) m (.loc a) (put out a b z) := by
  have assign : isAssign op = true := by rcases form with rfl|rfl <;> rfl
  have change : (op == "=") = false := by rcases form with rfl|rfl <;> rfl
  intro k vs
  refine To.step (u := .live (.eval r :: .eval l :: .binary i op true :: k) vs m) ?_ ?_ ?_
  · rcases form with rfl|rfl <;> rfl
  · rfl
  refine (rhs _ _).trans ((lhs _ _).trans (Segment.one ?_ rfl))
  change [applyBinary i op true k (.loc a :: v :: vs) out] = _
  have ok : binaryOp out i.ty op (.loc a) v = .ok (put out a b z,.loc a) := by
    simp [binaryOp,assign,change,slot.modifiable,slot.load readable,result,slot.write,
      Bind.bind,Except.bind,Pure.pure,Except.pure]
  simp [applyBinary,operands,ok]

theorem eval_subtract (ty : i.ty = .int)
    (rhs : Eval p r m (.num y) mid) (lhs : Eval p l mid (.loc a) out)
    (slot : Slot out a b g .int .live (.num x)) (fits : Fits (x-y)) :
    Eval p (.binary i "-=" l r) m (.loc a) (put out a b (.num (x-y))) := by
  refine eval_compound (.inl rfl) rhs lhs slot (by simp) ?_
  rw [ty]
  simp [binaryValue, integerOp, arithmetic_int fits, show ("-=".dropEnd 1).copy = "-" by decide +kernel]

theorem eval_increase (ty : i.ty = .int)
    (rhs : Eval p r m (.num y) mid) (lhs : Eval p l mid (.loc a) out)
    (slot : Slot out a b g .int .live (.num x)) (fits : Fits (x+y)) :
    Eval p (.binary i "+=" l r) m (.loc a) (put out a b (.num (x+y))) := by
  refine eval_compound (.inr rfl) rhs lhs slot (by simp) ?_
  rw [ty]
  simp [binaryValue, integerOp, arithmetic_int fits, show ("+=".dropEnd 1).copy = "+" by decide +kernel]

end Theseus.Logic.Indexed
