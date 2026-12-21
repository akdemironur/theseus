import Theseus.Framework.MutableInfer

/-! Operational rules for arithmetic with natural coordinates. Every signed
    operation needs its own bounds. A difference can become an unsigned
    mathematical quantity only after showing the operands are ordered. -/
namespace Theseus.Framework.Buffer.Discovery
open Logic

theorem quotient {n : Nat} {d : Int} (pos : 0 < d) (ok : Fits ↑(n / d.toNat)) :
    integerOp .int "/" ↑n d = .ok (.num ↑(n / d.toNat)) := by
  have eq : (↑n : Int).tdiv d = ↑(n / d.toNat) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_ediv, Int.toNat_of_nonneg (by omega)]
  simp only [integerOp, show (d == 0) = false by simp; omega, Bool.false_eq_true,
    ite_false, eq, arithmetic_int ok]
  rfl

theorem diffQuotient {x y : Nat} {d : Int} (ordered : y ≤ x)
    (pos : 0 < d) (ok : Fits ↑((x-y) / d.toNat)) :
    integerOp .int "/" (↑x - ↑y) d = .ok (.num ↑((x-y) / d.toNat)) := by
  rw [← Int.ofNat_sub ordered]
  exact quotient pos ok

theorem sum {x y : Nat} (ok : Fits (↑x + ↑y)) :
    integerOp .int "+" ↑x ↑y = .ok (.num ↑(x+y)) := by
  rw [Int.natCast_add]
  exact arithmetic_int ok

theorem product {x y : Nat} (ok : Fits (↑x * ↑y)) :
    integerOp .int "*" ↑x ↑y = .ok (.num ↑(x*y)) := by
  rw [Int.natCast_mul]
  exact arithmetic_int ok

theorem nonnegative {x : Int} (h : 0 ≤ x) : x = ↑x.toNat :=
  (Int.toNat_of_nonneg h).symm

/-- Prefer the cast-preserving rules before the general integer rules
    so an actual subscript still has a natural index after arithmetic. -/
macro "discover_steps " rights:ident xs:term:arg k:term:arg : tactic =>
  `(tactic| focus
    repeat' first
      | apply Mutable.Runs.returnInt
      | apply Mutable.Runs.returnVoid
      | apply (Scalar.equal (t := .bool))
      | apply (Scalar.different (t := .bool))
      | apply (Scalar.greater (t := .bool))
      | apply (Scalar.atMost (t := .bool))
      | apply (Scalar.atLeast (t := .bool))
      | apply Mutable.checkedWrite ($rights $xs $k)
      | (unfold Mutable.Within $rights; first | trivial | omega | mut_pointwise)
      | apply diffQuotient
      | apply quotient
      | apply product
      | apply sum
      | cpp_range_command
      | cpp_range_read_step
      | (apply Mutable.cell_eq; try simp only [List.length_set])
      | cpp_range_pure
      | (apply nonnegative; omega)
    all_goals try (simp only [Int.reduceToNat]; omega)
    all_goals try (unfold Logic.Fits; mut_instances; mut_pointwise))

end Theseus.Framework.Buffer.Discovery
