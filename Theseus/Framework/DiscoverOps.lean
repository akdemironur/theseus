import Theseus.Framework.MutableInfer

/-! Execution and observation rules for discovered loops. Each signed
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

macro "discovery_cut_bound " obs:ident : tactic =>
  `(tactic| (intros; unfold $obs; exact List.findIdx_le_length))

theorem cutAlign {xs a : List Int} {p : Int → Bool} {i : Nat} {Q : Prop}
    (same : a = xs) (ordered : xs.Pairwise (· ≤ ·)) (inside : i < xs.length)
    (rising : ∀ x y : Int, x ≤ y → p x = true → p y = true)
    (comparison : p (Mutable.cell a i) = false ↔ Q) :
    i < xs.findIdx p ↔ Q := by
  have read : Mutable.cell a i = xs[i] := by
    rw [same, Mutable.cell, List.getElem?_eq_getElem inside]
    rfl
  rw [← Scalar.partitionAt p xs ordered rising i inside, ← read]
  exact comparison

macro "discovery_cut_align " same:term:arg ordered:term:arg inside:term:arg : tactic =>
  `(tactic| (
    apply cutAlign $same $ordered $inside
    · simp only [decide_eq_true_eq] <;> intros <;> omega
    · simp only [decide_eq_false_iff_not] <;> omega))

open Mutable

theorem dropPrevious {xs : List Int} {i : Nat} (h : 0 < i) (k : i ≤ xs.length) :
    xs.drop (i-1) = cell xs (i-1) :: xs.drop i := by
  have ok : i-1 < xs.length := by omega
  rw [List.drop_eq_getElem_cons ok, Nat.sub_add_cancel h]
  simp [cell, List.getElem?_eq_getElem ok]

/-- A symbolic index has bounds only after introduction. Instantiate
    the old pointwise facts there before simplifying both sides of the
    step, so earlier cells retain the same meaning after normalization. -/
macro "discovery_cells" : tactic =>
  `(tactic| focus
    unfold Each
    intros
    try simp only [List.length_set] at *
    try simp (disch := ((try simp only [List.length_set]); omega)) only [cell_set, ite_self]
    all_goals (
      mut_instances
      simp (disch := omega) only [take_succ_cell, List.foldl_append, List.foldl_cons,
        List.foldl_nil, List.count_append, List.countP_append, List.count_singleton,
        List.countP_singleton, Int.max_def, Int.min_def] at *
      all_goals grind only))

/-- Small equational vocabulary for one observed slice. Only invoked
    on residual pure goals. Arithmetic and branching remain checked. -/
macro "discovery_pure" : tactic =>
  `(tactic| focus
    mut_pure
    all_goals try simp only [Int.max_def, Int.min_def] at *
    all_goals try mut_pointwise
    all_goals try discovery_cells
    all_goals (
      try simp (disch := omega) only [List.take_of_length_le, List.drop_eq_nil_of_le,
        take_succ_cell, dropPrevious, List.count_append, List.countP_append,
        List.count_singleton, List.countP_singleton, List.count_cons, List.countP_cons,
        List.count_nil, List.countP_nil, beq_iff_eq, decide_eq_true_eq, List.take_zero,
        List.all_nil, List.any_nil, List.all_cons, List.any_cons,
        List.all_append, List.any_append, Bool.and_eq_true_iff, Bool.or_eq_true_iff,
        List.reverse_append, List.reverse_singleton, List.reverse_nil, List.singleton_append,
        List.findIdx_cons, List.findIdx_nil, List.foldl_append, List.foldl_cons, List.foldl_nil,
        Int.max_def, Int.min_def,
        (show ∀ (i : Nat) (a : List Int), i = 0 → a.drop i = a by
          intro i a h; rw [h, List.drop_zero]),
        List.length_append, List.length_singleton, List.length_take, List.drop_zero, List.length_drop, List.filter_append, List.filter_cons] at *
      all_goals try (first | mut_pointwise | grind only)))

end Theseus.Framework.Buffer.Discovery
