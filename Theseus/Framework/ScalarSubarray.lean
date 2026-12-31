import Theseus.Framework.ScalarExtrema

/-! An interval is a contiguous middle list in an arbitrary decomposition
    of the input. Kadane's scan records the best nonempty suffix ending at
    each position. The outer fold chooses among these and its initial
    candidate, which determines whether the empty interval is admitted. -/
namespace Theseus.Framework.Buffer.Scalar

open Logic

/-- The scan starts with a sentinel zero. Its tail contains the best
    nonempty suffix sum at each successive endpoint. -/
theorem subarrayStep (xs : List Int) (pick : Int → Int → Int) (seed : Int)
    {i : Nat} (h : i < xs.length) :
    ((xs.take (i+1)).scanl (fun a x => pick 0 a + x) 0).tail.foldl pick seed =
      pick (((xs.take i).scanl (fun a x => pick 0 a + x) 0).tail.foldl pick seed)
        (pick 0 ((xs.take i).foldl (fun a x => pick 0 a + x) 0) + xs[i]) := by
  rw [List.take_succ_eq_append_getElem h, List.scanl_append,
    List.tail_append_of_ne_nil List.scanl_ne_nil, List.foldl_append]
  rfl

theorem subarrayHeadStep (xs : List Int) (pick : Int → Int → Int)
    {i : Nat} (positive : 1 ≤ i) (h : i < xs.length) :
    ((xs.take (i+1)).scanl (fun a x => pick 0 a + x) 0).tail.foldl pick ((xs.take (i+1)).headD 0) =
      pick (((xs.take i).scanl (fun a x => pick 0 a + x) 0).tail.foldl pick ((xs.take i).headD 0))
        (pick 0 ((xs.take i).foldl (fun a x => pick 0 a + x) 0) + xs[i]) := by
  have same : (xs.take (i+1)).headD 0 = (xs.take i).headD 0 := by
    cases i with
    | zero => omega
    | succ => cases xs <;> rfl
  rw [same, subarrayStep _ _ _ h]

/-- Both accumulators start at the first element in the nonempty variant. -/
theorem subarrayStart (xs : List Int) (pick : Int → Int → Int)
    (idem : ∀ x, pick x x = x) (h : 0 < xs.length) :
    (xs.take 1).foldl (fun a x => pick 0 a + x) 0 = xs[0] ∧
    ((xs.take 1).scanl (fun a x => pick 0 a + x) 0).tail.foldl pick ((xs.take 1).headD 0) = xs[0] := by
  cases xs with
  | nil => simp at h
  | cons x xs => simp [List.scanl_cons, idem]

theorem subarraySeedFits (xs : List Int) (h : 0 < xs.length) (safe : ∀ x ∈ xs, Fits x) :
    Fits (xs.headD 0) := by
  cases xs with
  | nil => simp at h
  | cons x xs => exact safe x (by simp)

private structure Selection (op : Int → Int → Int) (R : Int → Int → Prop) : Prop where
  pick : ∀ a b, op a b = a ∨ op a b = b
  extend : ∀ a b x, a = 0 ∨ R a b → R (a + x) (op 0 b + x)
  bound : ∀ a b c, R a b ∨ R a c → R a (op b c)

private theorem selectMax : Selection max (· ≤ ·) :=
  ⟨by intros; omega, by intros; omega, by intros; omega⟩

private theorem selectMin : Selection min (· ≥ ·) :=
  ⟨by intros; omega, by intros; omega, by intros; omega⟩

variable {op : Int → Int → Int} {R : Int → Int → Prop}

/-- The suffix used by a scan entry either starts at the current element
    or extends the preceding suffix. In both cases it contains this element. -/
private theorem suffixAttained (sel : Selection op R) (xs : List Int) :
    ∃ pre mid : List Int, xs = pre ++ mid ∧ (xs ≠ [] → mid ≠ []) ∧
      xs.foldl (fun acc x => op 0 acc + x) 0 = mid.sum := by
  rw [← List.reverse_reverse xs]
  generalize xs.reverse = ys
  induction ys with
  | nil => exact ⟨[], [], rfl, id, rfl⟩
  | cons x ys ih =>
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rcases sel.pick 0 (ys.reverse.foldl (fun acc x => op 0 acc + x) 0) with restart | keep
    · exact ⟨ys.reverse, [x], rfl, by simp, by rw [restart]; simp⟩
    · obtain ⟨pre, mid, split, _, sum⟩ := ih
      refine ⟨pre, mid ++ [x], ?_, by simp, ?_⟩
      · rw [split, List.append_assoc]
      · rw [keep, sum, List.sum_append]; simp

/-- At the end of an arbitrary nonempty interval, the scan value bounds
    the sum of that interval, independently of what came before it. -/
private theorem suffixOptimal (sel : Selection op R) (pre mid : List Int) (h : mid ≠ []) :
    R mid.sum ((pre ++ mid).foldl (fun acc x => op 0 acc + x) 0) := by
  revert h
  rw [← List.reverse_reverse mid]
  generalize mid.reverse = ys
  induction ys with
  | nil => simp
  | cons x ys ih =>
    intro _
    rw [List.reverse_cons, ← List.append_assoc, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.sum_append, List.sum_singleton]
    apply sel.extend
    by_cases h : ys.reverse = []
    · left; rw [h]; rfl
    · exact .inr (ih h)

private theorem foldBound (sel : Selection op R) (z seed : Int) (ys : List Int)
    (h : R z seed ∨ ∃ y ∈ ys, R z y) : R z (ys.foldl op seed) := by
  induction ys generalizing seed with
  | nil => simpa using h
  | cons x ys ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with initial | ⟨y, hy, bound⟩
    · exact .inl (sel.bound _ _ _ (.inl initial))
    · rcases List.mem_cons.mp hy with rfl | later
      · exact .inl (sel.bound _ _ _ (.inr bound))
      · exact .inr ⟨y, later, bound⟩

private def Attained (xs : List Int) (ok : List Int → Prop) (z : Int) : Prop :=
  ∃ pre mid post : List Int, xs = pre ++ mid ++ post ∧ ok mid ∧ z = mid.sum

private theorem subarray (sel : Selection op R) (xs : List Int) (seed : Int)
    (ok : List Int → Prop) (initial : Attained xs ok seed)
    (admitNonempty : ∀ mid, mid ≠ [] → ok mid) (empty : ok [] → R 0 seed) :
    Attained xs ok ((xs.scanl (fun acc x => op 0 acc + x) 0).tail.foldl op seed) ∧
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post → ok mid →
      R mid.sum ((xs.scanl (fun acc x => op 0 acc + x) 0).tail.foldl op seed) := by
  constructor
  · apply List.foldlRecOn
    · exact initial
    intro best earlier z hz
    rcases sel.pick best z with keep | take
    · rwa [keep]
    rw [take]
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hz
    rw [List.getElem_tail, List.getElem_scanl] at eq
    obtain ⟨pre, mid, split, nonempty, sum⟩ := suffixAttained sel (xs.take (i+1))
    refine ⟨pre, mid, xs.drop (i+1), ?_, admitNonempty mid (nonempty ?_), eq.symm.trans sum⟩
    · rw [← split, List.take_append_drop]
    · simp at hi
      apply List.ne_nil_of_length_pos
      rw [List.length_take]
      omega
  · intro pre mid post split valid
    apply foldBound sel
    by_cases h : mid = []
    · subst mid; exact .inl (empty valid)
    · right
      refine ⟨_, ?_, suffixOptimal sel pre mid h⟩
      rw [split, List.scanl_append, List.tail_append_of_ne_nil List.scanl_ne_nil]
      apply List.mem_append_left
      apply List.mem_of_getElem? (i := (pre ++ mid).length - 1)
      have pos : 0 < (pre ++ mid).length := by
        have := List.length_pos_iff.mpr h
        rw [List.length_append]
        omega
      rw [List.getElem?_tail, Nat.sub_add_cancel pos, List.getElem?_scanl,
        ite_eq_left (Nat.le_refl _), List.take_length]

private theorem firstAttained (xs : List Int) (h : 0 < xs.length) :
    Attained xs (· ≠ []) (xs.headD 0) := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact ⟨[], [x], xs, rfl, by simp, by simp⟩

theorem subarrayMax_spec (xs : List Int) :
    (∃ pre mid post : List Int, xs = pre ++ mid ++ post ∧
      (xs.scanl (fun acc x => max 0 acc + x) 0).tail.foldl max 0 = mid.sum) ∧
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post →
      mid.sum ≤ (xs.scanl (fun acc x => max 0 acc + x) 0).tail.foldl max 0 := by
  simpa only [Attained, true_and, true_implies] using subarray selectMax xs 0 (fun _ => True)
    ⟨[], [], xs, rfl, trivial, rfl⟩ (by simp) (by simp)

theorem subarrayMin_spec (xs : List Int) :
    (∃ pre mid post : List Int, xs = pre ++ mid ++ post ∧
      (xs.scanl (fun acc x => min 0 acc + x) 0).tail.foldl min 0 = mid.sum) ∧
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post →
      mid.sum ≥ (xs.scanl (fun acc x => min 0 acc + x) 0).tail.foldl min 0 := by
  simpa only [Attained, true_and, true_implies] using subarray selectMin xs 0 (fun _ => True)
    ⟨[], [], xs, rfl, trivial, rfl⟩ (by simp) (by simp)

theorem subarrayMaxNonempty_spec (xs : List Int) (h : 0 < xs.length) :
    (∃ pre mid post : List Int, xs = pre ++ mid ++ post ∧ mid ≠ [] ∧
      (xs.scanl (fun acc x => max 0 acc + x) 0).tail.foldl max (xs.headD 0) = mid.sum) ∧
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post → mid ≠ [] →
      mid.sum ≤ (xs.scanl (fun acc x => max 0 acc + x) 0).tail.foldl max (xs.headD 0) :=
  subarray selectMax xs _ _ (firstAttained xs h) (fun _ => id) (by simp)

theorem subarrayMinNonempty_spec (xs : List Int) (h : 0 < xs.length) :
    (∃ pre mid post : List Int, xs = pre ++ mid ++ post ∧ mid ≠ [] ∧
      (xs.scanl (fun acc x => min 0 acc + x) 0).tail.foldl min (xs.headD 0) = mid.sum) ∧
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post → mid ≠ [] →
      mid.sum ≥ (xs.scanl (fun acc x => min 0 acc + x) 0).tail.foldl min (xs.headD 0) :=
  subarray selectMin xs _ _ (firstAttained xs h) (fun _ => id) (by simp)

private theorem subarraySafe (sel : Selection op R) (limit : Int) (zero : R 0 limit)
    (within : ∀ a b, R a b → Fits b → R a limit)
    (step : ∀ acc x, Fits x → R (op 0 acc + x) limit → Fits (op 0 acc + x))
    (xs : List Int) (items : ∀ x ∈ xs, Fits x) :
    (∀ z ∈ xs.scanl (fun acc x => op 0 acc + x) 0, Fits z) ↔
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post → R mid.sum limit := by
  constructor
  · intro safe pre mid post split
    by_cases h : mid = []
    · subst mid
      exact zero
    apply within _ _ (suffixOptimal sel pre mid h)
    subst xs
    have bound := foldPrefixFits _ _ _ safe (i := (pre ++ mid).length) (by simp)
    simpa only [List.take_append_length] using bound
  · intro bounds z hz
    obtain ⟨i, hi, eq⟩ := List.getElem_of_mem hz
    rw [List.getElem_scanl] at eq
    subst z
    cases i with
    | zero => exact show Fits 0 by unfold Fits; decide
    | succ i =>
      have inside : i < xs.length := by simpa using hi
      obtain ⟨pre, mid, split, _, sum⟩ := suffixAttained sel (xs.take (i+1))
      have best := bounds pre mid (xs.drop (i+1)) (by rw [← split, List.take_append_drop])
      rw [← sum, foldStep _ _ _ inside] at best
      rw [foldStep _ _ _ inside]
      exact step _ _ (items _ (List.getElem_mem _)) best

/-- A maximum-sum scan discards negative running sums before adding.
    Only the upper limit constrains sums of contiguous intervals. -/
theorem subarrayMaxSafe_iff (xs : List Int)
    (items : ∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) :
    (∀ z ∈ xs.scanl (fun acc x => max 0 acc + x) 0, -2147483648 ≤ z ∧ z ≤ 2147483647) ↔
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post → mid.sum ≤ 2147483647 :=
  subarraySafe selectMax 2147483647 (by decide) (by unfold Fits; intros; omega)
    (by unfold Fits; intros; omega) xs items

/-- Dually the minimum-sum scan imposes only the lower limit. -/
theorem subarrayMinSafe_iff (xs : List Int)
    (items : ∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) :
    (∀ z ∈ xs.scanl (fun acc x => min 0 acc + x) 0, -2147483648 ≤ z ∧ z ≤ 2147483647) ↔
    ∀ pre mid post : List Int, xs = pre ++ mid ++ post → -2147483648 ≤ mid.sum :=
  subarraySafe selectMin (-2147483648) (by decide) (by unfold Fits; intros; omega)
    (by unfold Fits; intros; omega) xs items

end Theseus.Framework.Buffer.Scalar
