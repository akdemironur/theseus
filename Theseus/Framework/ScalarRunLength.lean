import Theseus.Framework.ScalarSuffix

/-! A contiguous run is a suffix of some prefix. Its maximal length at
    each endpoint is the distance back to the first failing element. -/
namespace Theseus.Framework.Buffer.Scalar

variable {α : Type}

/-- Maximum length of a matching suffix over all prefixes, including the empty prefix. -/
def longestRun (xs : List α) (p : α → Bool) : Nat :=
  ((List.range (xs.length + 1)).map fun i =>
    (xs.take i).reverse.findIdx (fun x => !(p x))).foldl max 0

/-- Fold the statement's list expression into the proof library definition. -/
theorem longestRun_eq (xs : List α) (p : α → Bool) :
    ((List.range (xs.length + 1)).map fun i =>
      (xs.take i).reverse.findIdx (fun x => !(p x))).foldl max 0 = longestRun xs p := rfl

theorem longestRunNil (p : α → Bool) : longestRun [] p = 0 := rfl

theorem longestRun_singleton (p : α → Bool) (x : α) :
    decide (longestRun [x] p = 1) = p x := by
  cases h : p x <;> simp [longestRun, List.range_succ, List.findIdx_cons, h]

/-- Boolean equality keeps the predicate independent of the decision
    instance attached to the generated objective before unfolding. -/
theorem longestRun_singleton_beq (p : α → Bool) (x : α) :
    (longestRun [x] p == 1) = p x := by
  rw [Bool.beq_eq_decide_eq, longestRun_singleton]

private theorem leLongestRun (xs : List α) (p : α → Bool) (n : Nat) :
    n ≤ longestRun xs p ↔
      ∃ i ≤ xs.length, n ≤ (xs.take i).reverse.findIdx (fun x => !(p x)) := by
  let lengths := (List.range (xs.length + 1)).map fun i =>
    (xs.take i).reverse.findIdx (fun x => !(p x))
  have ne : lengths ≠ [] := by simp [lengths]
  change n ≤ lengths.foldl max 0 ↔ _
  rw [List.foldl_max_eq_max ne, Nat.zero_max]
  constructor
  · intro bound
    obtain ⟨i, inside, eq⟩ := List.mem_map.mp (List.max_mem ne)
    exact ⟨i, Nat.le_of_lt_succ (List.mem_range.mp inside), eq.symm ▸ bound⟩
  · rintro ⟨i, inside, bound⟩
    apply Nat.le_trans bound
    apply List.le_max_of_mem
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr (Nat.lt_succ_of_le inside), rfl⟩

/-- A length is attainable exactly when some contiguous sublist of that
    length consists solely of matching elements. -/
theorem longestRun_spec (xs : List α) (p : α → Bool) (n : Nat) :
    n ≤ longestRun xs p ↔
      ∃ ys, List.IsInfix ys xs ∧ ys.length = n ∧ ∀ x ∈ ys, p x = true := by
  rw [leLongestRun]
  constructor
  · rintro ⟨i, _, bound⟩
    let back := (xs.take i).reverse
    have enough : n ≤ back.length := Nat.le_trans bound List.findIdx_le_length
    have good : List.IsPrefix (back.take n) (back.takeWhile p) := by
      rw [List.takeWhile_eq_take_findIdx_not]
      exact List.take_prefix_take_left bound
    refine ⟨(back.take n).reverse, List.infix_iff_suffix_prefix.mpr
      ⟨xs.take i, ?_, List.take_prefix _ _⟩, ?_, ?_⟩
    · simpa only [back, List.reverse_reverse] using (List.take_prefix n back).reverse
    · rw [List.length_reverse, List.length_take_of_le enough]
    · intro x hx
      exact List.all_eq_true.mp List.all_takeWhile x (good.mem (List.mem_reverse.mp hx))
  · rintro ⟨ys, sub, rfl, good⟩
    obtain ⟨zs, suffix, pre⟩ := List.infix_iff_suffix_prefix.mp sub
    refine ⟨zs.length, pre.length_le, ?_⟩
    rw [← List.prefix_iff_eq_take.mp pre]
    have all : ys.reverse.findIdx (fun x => !(p x)) = ys.reverse.length := by
      apply List.findIdx_eq_length.mpr
      intro x hx
      simp [good x (List.mem_reverse.mp hx)]
    simpa only [all, List.length_reverse] using suffix.reverse.findIdx_le (p := fun x => !(p x))

theorem longestRunBound (xs : List α) (p : α → Bool) :
    longestRun xs p ≤ xs.length := by
  obtain ⟨i, inside, bound⟩ := (leLongestRun xs p _).mp (Nat.le_refl _)
  exact Nat.le_trans bound (Nat.le_trans (sinceLastPrefix _ _ _) inside)

theorem longestRunPrefix (xs : List α) (p : α → Bool) (i : Nat) :
    longestRun (xs.take i) p ≤ i :=
  Nat.le_trans (longestRunBound _ _) (List.length_take_le i xs)

theorem streakLeLongestRun (xs : List α) (p : α → Bool) :
    xs.reverse.findIdx (fun x => !(p x)) ≤ longestRun xs p := by
  exact (leLongestRun xs p _).mpr ⟨xs.length, Nat.le_refl _, by rw [List.take_length]⟩

theorem streakStep (xs : List α) (p : α → Bool) {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).reverse.findIdx (fun x => !(p x)) =
      if p xs[i] then (xs.take i).reverse.findIdx (fun x => !(p x)) + 1 else 0 := by
  rw [sinceLastStep xs _ h]
  cases p xs[i] <;> rfl

private theorem longestRunTake (xs : List α) (p : α → Bool) {i : Nat} (h : i ≤ xs.length) :
    longestRun (xs.take i) p =
      ((List.range (i + 1)).map fun j =>
        (xs.take j).reverse.findIdx (fun x => !(p x))).foldl max 0 := by
  unfold longestRun
  rw [List.length_take_of_le h]
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt_succ (List.mem_range.mp hj))]

theorem longestRunStep (xs : List α) (p : α → Bool) {i : Nat} (h : i < xs.length) :
    longestRun (xs.take (i+1)) p =
      if p xs[i] then
        max (longestRun (xs.take i) p) ((xs.take i).reverse.findIdx (fun x => !(p x)) + 1)
      else longestRun (xs.take i) p := by
  rw [longestRunTake xs p h, longestRunTake xs p (Nat.le_of_lt h),
    List.range_succ (n := i+1), List.map_append, List.map_singleton, List.foldl_append,
    List.foldl_cons, List.foldl_nil, streakStep xs p h]
  split <;> simp

end Theseus.Framework.Buffer.Scalar
