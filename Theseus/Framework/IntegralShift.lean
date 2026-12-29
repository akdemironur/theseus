import Theseus.Framework.Integral

/-! N4861 [expr.shift] for the four promoted integer representations.
Clang supplies the promoted operands and the left operand's result type.
The rules below use that width even if the count has a different type. -/
namespace Theseus.Framework.Integral.Width

variable (w : Width) {x n y : Int} {op : String}

/-- [expr.shift]/1. A bad count is diagnosed in both directions. -/
theorem shiftInvalid (dir : op = "<<" ∨ op = ">>")
    (bad : n < 0 ∨ (w.type.bits : Int) ≤ n) :
    integerOp w.type op x n = .error (.ub "invalid shift count") := by
  have invalid : (decide (n < 0) || decide (n ≥ (w.type.bits : Int))) = true := by
    simpa only [Bool.or_eq_true, decide_eq_true_eq] using bad
  rcases dir with rfl | rfl <;> simp only [integerOp, invalid, ↓reduceIte] <;> rfl

/-- [expr.shift]/2. The signed result also uses modular conversion. The
    product itself need not fit the signed arithmetic range. -/
theorem shiftLeft (lo : 0 ≤ n) (hi : n < (w.type.bits : Int)) :
    integerOp w.type "<<" x n = .ok (.num (w.image (x * 2 ^ n.toNat))) := by
  simp only [integerOp, Int.not_lt.mpr lo, Int.not_le.mpr hi, decide_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change Except.ok (convert w.type (x * 2 ^ n.toNat)) = _
  rw [conversion]

/-- A representable result is correct exactly when it satisfies the
    standard's congruence modulo two raised to the result width. -/
theorem shiftLeft_exact (lo : 0 ≤ n) (hi : n < (w.type.bits : Int)) :
    integerOp w.type "<<" x n = .ok (.num y) ↔
      w.Representable y ∧
      (x * 2 ^ n.toNat) % 2 ^ w.type.bits = y % 2 ^ w.type.bits := by
  rw [w.shiftLeft lo hi, Except.ok.injEq, Value.num.injEq, w.exact, w.modeled]
  rfl

private theorem quotientRange (fits : w.Representable x) (n : Nat) :
    w.Representable (x / 2 ^ n) := by
  have pos : 0 < (2 : Int) ^ n := Int.pow_pos (by decide)
  cases w <;> simp only [Representable, Logic.Fits] at fits ⊢ <;> constructor
  all_goals first
    | apply Int.le_ediv_of_mul_le pos; omega
    | apply Int.ediv_le_of_le_mul pos; omega
    | apply (Int.ediv_lt_iff_lt_mul pos).mpr; omega

/-- [expr.shift]/3. Euclidean division by a positive power of two rounds
    toward negative infinity, including for negative odd inputs. -/
theorem shiftRight (fits : w.Representable x)
    (lo : 0 ≤ n) (hi : n < (w.type.bits : Int)) :
    integerOp w.type ">>" x n = .ok (.num (x / 2 ^ n.toNat)) := by
  simp only [integerOp, Int.not_lt.mpr lo, Int.not_le.mpr hi, decide_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  change Except.ok (convert w.type (x / 2 ^ n.toNat)) = _
  rw [conversion, (w.id_iff).mpr (w.quotientRange fits _)]

theorem shiftRight_exact (fits : w.Representable x)
    (lo : 0 ≤ n) (hi : n < (w.type.bits : Int)) :
    integerOp w.type ">>" x n = .ok (.num y) ↔
      y * 2 ^ n.toNat ≤ x ∧ x < (y + 1) * 2 ^ n.toNat := by
  have pos : 0 < (2 : Int) ^ n.toNat := Int.pow_pos (by decide)
  rw [w.shiftRight fits lo hi, Except.ok.injEq, Value.num.injEq,
    ← Int.le_ediv_iff_mul_le pos, ← Int.ediv_lt_iff_lt_mul pos]
  omega

end Theseus.Framework.Integral.Width

namespace Theseus.Logic
open Framework.Integral

variable {p : Program} {m mid out : Memory} {i : Info} {op : String}
  {l r : Expr} {x n : Int}

/-- [expr.shift]/4. The right operand starts in the memory left by the
    left one. Neither operand needs to be read-only. -/
theorem Eval.shiftOrdered (dir : op = "<<" ∨ op = ">>")
    (left : Eval p l m (.num x) mid) (right : Eval p r mid (.num n) out)
    (k : Code) (vs : Stack) :
    To p (.live (.eval (.binary i op l r) :: k) vs m)
      (.live (.binary i op false :: k) (.num n :: .num x :: vs) out) := by
  have first : To p (.live (.eval (.binary i op l r) :: k) vs m)
      (.live (.eval l :: .eval r :: .binary i op false :: k) vs m) := by
    rcases dir with rfl | rfl <;> exact Segment.one rfl rfl
  exact first.trans ((left _ _).trans (right _ _))

private theorem shiftStep (dir : op = "<<" ∨ op = ">>")
    (left : Eval p l m (.num x) mid) (right : Eval p r mid (.num n) out)
    {res : Checked Value} (computed : integerOp i.ty op x n = res)
    (k : Code) (vs : Stack) :
    To p (.live (.eval (.binary i op l r) :: k) vs m)
      (match res with
       | .ok v => .live k (v :: vs) out
       | .error f => checked i (.error f)) := by
  refine (Eval.shiftOrdered dir left right k vs).trans (Segment.one ?_ rfl)
  change [applyBinary i op false k (.num n :: .num x :: vs) out] = _
  have eval : binaryOp out i.ty op (.num x) (.num n) =
      res.bind (fun v => Except.ok (out,v)) := by
    rw [← computed]
    rcases dir with rfl | rfl <;> rfl
  simp only [applyBinary, operands, Bool.false_eq_true, ↓reduceIte, eval]
  cases res <;> rfl

theorem Eval.shiftInvalid (w : Width) (ty : i.ty = w.type)
    (dir : op = "<<" ∨ op = ">>")
    (left : Eval p l m (.num x) mid) (right : Eval p r mid (.num n) out)
    (bad : n < 0 ∨ (w.type.bits : Int) ≤ n) (k : Code) (vs : Stack) :
    To p (.live (.eval (.binary i op l r) :: k) vs m)
      (checked i (.error (.ub "invalid shift count"))) :=
  shiftStep (i := i) (res := .error (.ub "invalid shift count"))
    dir left right (by rw [ty]; exact w.shiftInvalid dir bad) k vs

theorem Eval.shl (w : Width) (ty : i.ty = w.type)
    (left : Eval p l m (.num x) mid) (right : Eval p r mid (.num n) out)
    (lo : 0 ≤ n) (hi : n < (w.type.bits : Int)) :
    Eval p (.binary i "<<" l r) m (.num (w.image (x * 2 ^ n.toNat))) out :=
  shiftStep (i := i) (res := .ok (.num (w.image (x * 2 ^ n.toNat))))
    (.inl rfl) left right (by rw [ty]; exact w.shiftLeft lo hi)

theorem Eval.shr (w : Width) (ty : i.ty = w.type)
    (left : Eval p l m (.num x) mid) (right : Eval p r mid (.num n) out)
    (fits : w.Representable x) (lo : 0 ≤ n) (hi : n < (w.type.bits : Int)) :
    Eval p (.binary i ">>" l r) m (.num (x / 2 ^ n.toNat)) out :=
  shiftStep (i := i) (res := .ok (.num (x / 2 ^ n.toNat)))
    (.inr rfl) left right (by rw [ty]; exact w.shiftRight fits lo hi)

namespace Source
variable {Γ : Context}

theorem Reads.shl (w : Width) (ty : i.ty = w.type)
    (left : Reads p Γ l x) (right : Reads p Γ r n)
    (lo : 0 ≤ n) (hi : n < (w.type.bits : Int)) :
    Reads p Γ (.binary i "<<" l r) (w.image (x * 2 ^ n.toNat)) :=
  fun m h => Eval.shl w ty (left m h) (right m h) lo hi

theorem Reads.shr (w : Width) (ty : i.ty = w.type)
    (left : Reads p Γ l x) (right : Reads p Γ r n)
    (fits : w.Representable x) (lo : 0 ≤ n) (hi : n < (w.type.bits : Int)) :
    Reads p Γ (.binary i ">>" l r) (x / 2 ^ n.toNat) :=
  fun m h => Eval.shr w ty (left m h) (right m h) fits lo hi

end Source
end Theseus.Logic
