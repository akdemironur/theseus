import Theseus.Framework.ScalarCall

/-! Prefix counts, monotone predicates and signed integer division. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

variable {α : Type}

theorem countPStep (xs : List α) (p : α → Bool) {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).countP p =
      (xs.take i).countP p + if p xs[i] then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.countP_append, List.countP_singleton]

theorem countStep [BEq α] [LawfulBEq α] [DecidableEq α]
    (xs : List α) (key : α) {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).count key =
      (xs.take i).count key + if xs[i] = key then 1 else 0 := by
  simpa only [List.count_eq_countP, beq_iff_eq] using countPStep xs (· == key) h

theorem countPBound (xs : List α) (p : α → Bool) :
    xs.countP p ≤ xs.length := List.countP_le_length

theorem countBound [BEq α] (xs : List α) (key : α) :
    xs.count key ≤ xs.length := List.count_le_length

theorem countPPrefix (xs : List α) (p : α → Bool) (i : Nat) :
    (xs.take i).countP p ≤ i :=
  Nat.le_trans (countPBound _ _) (by rw [List.length_take]; exact Nat.min_le_left ..)

theorem countPrefix [BEq α] (xs : List α) (key : α) (i : Nat) :
    (xs.take i).count key ≤ i := countPPrefix xs (· == key) i

/-- Each element after the first completes one adjacent pair.
    The empty prefix and a singleton both contain no pairs. -/
theorem takeAdjacent (xs : List α) (i : Nat) :
    (xs.take i).zip (xs.take i).tail = (xs.zip xs.tail).take (i - 1) := by
  apply List.ext_getElem
  · simp only [List.length_zip, List.length_tail, List.length_take]; omega
  · intros; simp only [List.getElem_zip, List.getElem_tail, List.getElem_take]

theorem pairCountBound (xs : List Int) (pred : Int × Int → Bool) :
    (xs.zip xs.tail).countP pred ≤ xs.length :=
  Nat.le_trans (countPBound _ _) (by rw [List.length_zip]; exact Nat.min_le_left ..)

theorem pairCountStart (xs : List Int) (pred : Int × Int → Bool) :
    ((xs.take 1).zip (xs.take 1).tail).countP pred = 0 := by
  rw [takeAdjacent]
  rfl

theorem pairCountStep (xs : List Int) (pred : Int × Int → Bool) {i : Nat}
    (positive : 1 ≤ i) (inside : i < xs.length) :
    ((xs.take (i+1)).zip (xs.take (i+1)).tail).countP pred =
      ((xs.take i).zip (xs.take i).tail).countP pred + if pred (xs[i-1], xs[i]) then 1 else 0 := by
  have h : i - 1 < (xs.zip xs.tail).length := by rw [List.length_zip, List.length_tail]; omega
  rw [takeAdjacent, takeAdjacent, Nat.add_sub_cancel]
  simpa only [List.getElem_zip, List.getElem_tail, Nat.sub_add_cancel positive] using
    countPStep _ pred h

/-- A two-ended fold consumes the complement of the live interval. -/
theorem countOutsideLeft (xs : List α) (p : α → Bool) {i : Nat} (r : Nat)
    (h : i < xs.length) :
    (xs.take (i+1) ++ xs.drop r).countP p =
      (xs.take i ++ xs.drop r).countP p + if p xs[i] then 1 else 0 := by
  rw [List.countP_append, List.countP_append, countPStep _ _ h, Nat.add_right_comm]

theorem countOutsideRight (xs : List α) (p : α → Bool) (i : Nat) {r : Nat}
    (pos : 0 < r) (last : r ≤ xs.length) :
    (xs.take i ++ xs.drop (r-1)).countP p =
      (xs.take i ++ xs.drop r).countP p + if p xs[r-1] then 1 else 0 := by
  rw [List.drop_eq_getElem_cons (by omega : r-1 < xs.length), Nat.sub_add_cancel pos,
    List.countP_append, List.countP_append, List.countP_cons]
  omega

/-- Once true, the predicate stays true on the rest of the list. This
    premise allows repetitions and covers both empty and full partitions. -/
theorem partitionOfPairwise (p : α → Bool) (xs : List α)
    (ordered : xs.Pairwise (fun x y => p x = true → p y = true))
    (i : Nat) (inside : i < xs.length) :
    p xs[i] = false ↔ i < xs.findIdx p := by
  rw [List.lt_findIdx_iff]
  constructor
  · intro miss
    refine ⟨inside, ?_⟩
    intro j le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact miss
    · have later := ordered.rel_getElem_of_lt (Nat.lt_trans lt inside) inside lt
      simpa [miss] using later
  · rintro ⟨_, all⟩
    exact all i (Nat.le_refl _)

theorem partitionAt (p : Int → Bool) (xs : List Int) (sorted : xs.Pairwise (· ≤ ·))
    (rising : ∀ x y : Int, x ≤ y → p x = true → p y = true)
    (i : Nat) (inside : i < xs.length) :
    p xs[i] = false ↔ i < xs.findIdx p :=
  partitionOfPairwise p xs (sorted.imp (rising _ _)) i inside

section
variable {x y : Int} {P : Prop} [Decidable P] {t : Ty}

theorem different (eq : x ≠ y ↔ P) :
    integerOp t "!=" x y = .ok (boolean (decide P)) := by
  change Except.ok (boolean (x != y)) = _
  rw [show (x != y) = decide P from Bool.eq_iff_iff.mpr (by simp [eq])]

theorem greater (eq : x > y ↔ P) :
    integerOp t ">" x y = .ok (boolean (decide P)) := by
  change Except.ok (boolean (decide (x > y))) = _
  simp [eq]

theorem atMost (eq : x ≤ y ↔ P) :
    integerOp t "<=" x y = .ok (boolean (decide P)) := by
  change Except.ok (boolean (decide (x ≤ y))) = _
  simp [eq]

theorem atLeast (eq : x ≥ y ↔ P) :
    integerOp t ">=" x y = .ok (boolean (decide P)) := by
  change Except.ok (boolean (decide (x ≥ y))) = _
  simp [eq]

end

/-- Truncation agrees with natural division for an ordered, bounded difference. -/
theorem halfDiff {lo hi : Nat} (ordered : lo ≤ hi) (fits : hi ≤ 2147483647) :
    integerOp .int "/" (↑hi - ↑lo) 2 = .ok (.num ↑((hi-lo)/2)) := by
  have eq : (↑hi - ↑lo : Int).tdiv 2 = ↑((hi-lo)/2) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by omega), Int.natCast_ediv, Int.ofNat_sub ordered]
    rfl
  have safe : Fits (↑((hi-lo)/2 : Nat) : Int) := by unfold Fits; omega
  simp only [integerOp, show ((2:Int) == 0) = false by rfl, Bool.false_eq_true,
    ite_false, eq, arithmetic_int safe]
  rfl

end Theseus.Framework.Buffer.Scalar
