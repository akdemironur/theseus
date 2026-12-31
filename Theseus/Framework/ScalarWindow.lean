import Theseus.Framework.ScalarExtrema

/-! Sliding sums of consecutive readings. The first full window seeds
    the extremum, so strictly negative maxima and strictly positive
    minima survive. The empty candidate list alone defaults to zero. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

def windowSum (xs : List Int) (k i : Nat) : Int :=
  ((xs.drop i).take k).sum

/-- At width k, the full windows start at 0 through length − k inclusive.
    Subtracting k after adding one makes the range empty on a short input. -/
def windowSums (xs : List Int) (k : Nat) : List Int :=
  (List.range (xs.length + 1 - k)).map (windowSum xs k)

def windowBest (xs : List Int) (k : Nat) (pick : Int → Int → Int) : Int :=
  (windowSums xs k).foldl pick ((windowSums xs k).headD 0)

theorem windowBest_eq (xs : List Int) (k : Nat) (pick : Int → Int → Int) :
    (let sums := (List.range (xs.length + 1 - k)).map fun i => ((xs.drop i).take k).sum
     sums.foldl pick (sums.headD 0)) = windowBest xs k pick := rfl

theorem windowShort (xs : List Int) (k : Nat) (pick : Int → Int → Int)
    (short : xs.length < k) : windowBest xs k pick = 0 := by
  simp [windowBest, windowSums, Nat.sub_eq_zero_of_le short]

theorem windowSum_mem (xs : List Int) (k : Nat) (z : Int) :
    z ∈ windowSums xs k ↔ ∃ i : Nat, i + k ≤ xs.length ∧ z = windowSum xs k i := by
  simp only [windowSums, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, inside, rfl⟩
    exact ⟨i, by omega, rfl⟩
  · rintro ⟨i, inside, rfl⟩
    exact ⟨i, by omega, rfl⟩

/-- Every candidate is a sum over a contiguous interval of exactly
    k readings, and every such interval contributes a candidate. -/
theorem windowSum_infix (xs : List Int) (k : Nat) (z : Int) :
    z ∈ windowSums xs k ↔
      ∃ mid : List Int, List.IsInfix mid xs ∧ mid.length = k ∧ z = mid.sum := by
  rw [windowSum_mem]
  constructor
  · rintro ⟨i, inside, rfl⟩
    refine ⟨(xs.drop i).take k, ?_, ?_, rfl⟩
    · refine ⟨xs.take i, (xs.drop i).drop k, ?_⟩
      rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
    · rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]
  · rintro ⟨mid, ⟨pre, post, rfl⟩, rfl, rfl⟩
    refine ⟨pre.length, ?_, ?_⟩
    · simp only [List.length_append]; omega
    · rw [windowSum, List.append_assoc, List.drop_append_length, List.take_append_length]

private theorem fullWindows (xs : List Int) (k : Nat) (ready : k ≤ xs.length) :
    0 < (windowSums xs k).length := by
  simp only [windowSums, List.length_map, List.length_range]
  omega

theorem windowMax_spec (xs : List Int) (k : Nat) (ready : k ≤ xs.length) :
    (∃ i : Nat, i + k ≤ xs.length ∧ windowBest xs k max = windowSum xs k i) ∧
      ∀ i : Nat, i + k ≤ xs.length → windowSum xs k i ≤ windowBest xs k max := by
  obtain ⟨mem, best⟩ := headMax_spec _ (fullWindows xs k ready)
  exact ⟨(windowSum_mem xs k _).mp mem,
    fun i hi => best _ ((windowSum_mem xs k _).mpr ⟨i, hi, rfl⟩)⟩

theorem windowMin_spec (xs : List Int) (k : Nat) (ready : k ≤ xs.length) :
    (∃ i : Nat, i + k ≤ xs.length ∧ windowBest xs k min = windowSum xs k i) ∧
      ∀ i : Nat, i + k ≤ xs.length → windowBest xs k min ≤ windowSum xs k i := by
  obtain ⟨mem, best⟩ := headMin_spec _ (fullWindows xs k ready)
  exact ⟨(windowSum_mem xs k _).mp mem,
    fun i hi => best _ ((windowSum_mem xs k _).mpr ⟨i, hi, rfl⟩)⟩

/-- This identity concerns mathematical sums. The implementation need
    not form either long prefix sum in machine arithmetic. -/
theorem windowPrefix (xs : List Int) (k i : Nat) :
    windowSum xs k i = (xs.take (i+k)).sum - (xs.take i).sum := by
  have add := congrArg List.sum (List.take_append_drop i (xs.take (i+k)))
  rw [List.sum_append, List.take_take, Nat.min_eq_left (by omega)] at add
  rw [windowSum, List.take_drop]
  omega

theorem windowShift (xs : List Int) (k : Nat) {i : Nat} (inside : i + k < xs.length) :
    windowSum xs k i - xs[i]'(by omega) + xs[i+k] = windowSum xs k (i+1) := by
  rw [windowPrefix, windowPrefix, Nat.add_right_comm i 1 k,
    List.take_succ_eq_append_getElem inside, List.take_succ_eq_append_getElem (show i < xs.length by omega)]
  simp only [List.sum_append, List.sum_singleton]
  omega

/-- Current sum after j readings, including an incomplete first window. -/
def rollingSum (xs : List Int) (k j : Nat) : Int :=
  ((xs.take j).drop (j-k)).sum

theorem rollingSumFill (xs : List Int) (k : Nat) {j : Nat} (early : j ≤ k) :
    rollingSum xs k j = (xs.take j).sum := by
  simp [rollingSum, Nat.sub_eq_zero_of_le early]

theorem rollingSumFull (xs : List Int) (k : Nat) {j : Nat} (ready : k ≤ j) :
    rollingSum xs k j = windowSum xs k (j-k) := by
  rw [rollingSum, windowSum, List.take_drop, Nat.sub_add_cancel ready]

theorem rollingFillStep (xs : List Int) (k : Nat) {j : Nat} (early : j < k)
    (inside : j < xs.length) : rollingSum xs k (j+1) = rollingSum xs k j + xs[j] := by
  rw [rollingSumFill _ _ early, rollingSumFill _ _ (Nat.le_of_lt early),
    List.take_succ_eq_append_getElem inside, List.sum_append, List.sum_singleton]

theorem rollingShiftStep (xs : List Int) (k : Nat) {j : Nat} (ready : k ≤ j)
    (inside : j < xs.length) :
    rollingSum xs k (j+1) = rollingSum xs k j - xs[j-k] + xs[j] := by
  have shift := windowShift xs k (i := j-k) (by omega)
  simp only [Nat.sub_add_cancel ready] at shift
  rw [rollingSumFull _ _ (Nat.le.step ready), rollingSumFull _ _ ready,
    show j + 1 - k = j - k + 1 by omega, shift]

/-- Earlier windows keep their values when the next reading arrives. -/
private theorem windowSumsTake (xs : List Int) (k : Nat) {j : Nat} (inside : j ≤ xs.length) :
    windowSums (xs.take j) k = (List.range (j + 1 - k)).map (windowSum xs k) := by
  unfold windowSums
  rw [List.length_take_of_le inside]
  apply List.map_congr_left
  intro i hi
  have bound := List.mem_range.mp hi
  rw [windowSum, List.drop_take, List.take_take, Nat.min_eq_left (by omega), windowSum]

theorem windowBestStart (xs : List Int) (k : Nat) (pick : Int → Int → Int)
    (idem : ∀ x, pick x x = x) (ready : k ≤ xs.length) :
    windowBest (xs.take k) k pick = (xs.take k).sum := by
  rw [windowBest, windowSumsTake _ _ ready, show k + 1 - k = 1 by omega]
  change pick (windowSum xs k 0) (windowSum xs k 0) = _
  rw [idem]
  rfl

theorem windowBestStep (xs : List Int) (k : Nat) (pick : Int → Int → Int)
    {j : Nat} (ready : k ≤ j) (inside : j < xs.length) :
    windowBest (xs.take (j+1)) k pick =
      pick (windowBest (xs.take j) k pick) (windowSum xs k (j+1-k)) := by
  have next : windowSums (xs.take (j+1)) k =
      windowSums (xs.take j) k ++ [windowSum xs k (j+1-k)] := by
    rw [windowSumsTake _ _ inside, windowSumsTake _ _ (Nat.le_of_lt inside),
      show j + 1 + 1 - k = (j + 1 - k) + 1 by omega,
      List.range_succ, List.map_append, List.map_singleton]
  have full := fullWindows (xs.take j) k (by rw [List.length_take_of_le (Nat.le_of_lt inside)]; exact ready)
  rw [windowBest, next, List.foldl_append, windowBest]
  cases h : windowSums (xs.take j) k with
  | nil => rw [h] at full; contradiction
  | cons => rfl

/-- A new reading either leaves the result at the empty default, forms
    the first full window, or competes with the best earlier window. -/
theorem windowPrefixStep (xs : List Int) (k : Nat) (pick : Int → Int → Int)
    (idem : ∀ x, pick x x = x) {j : Nat} (inside : j < xs.length) :
    windowBest (xs.take (j+1)) k pick =
      if j+1 < k then 0 else if j+1 = k then rollingSum xs k (j+1)
      else pick (windowBest (xs.take j) k pick) (rollingSum xs k (j+1)) := by
  split
  · apply windowShort; rw [List.length_take_of_le inside]; assumption
  split
  · subst k
    rw [windowBestStart _ _ _ idem inside, rollingSumFill _ _ (Nat.le_refl _)]
  · rw [windowBestStep _ _ _ (by omega) inside, rollingSumFull _ _ (by omega)]

/-- The subtraction that precedes an addition has its own range
    obligation, even when every full window sum is representable. -/
theorem rollingRemove (xs : List Int) (k : Nat) {j : Nat} (positive : 0 < k)
    (ready : k ≤ j) (inside : j < xs.length) :
    rollingSum xs k j - xs[j-k] = ((xs.take j).drop (j+1-k)).sum := by
  have start : j-k < (xs.take j).length := by rw [List.length_take]; omega
  rw [rollingSum, List.drop_eq_getElem_cons start, List.sum_cons, List.getElem_take,
    show j+1-k = j-k+1 by omega]
  omega

theorem windowBestFits (xs : List Int) (k : Nat) (pick : Int → Int → Int)
    (choose : ∀ x y, pick x y = x ∨ pick x y = y)
    (safe : ∀ j ∈ List.range (xs.length+1), Fits (rollingSum xs k j)) :
    Fits (windowBest xs k pick) := by
  have items : ∀ z ∈ windowSums xs k, Fits z := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := (windowSum_mem xs k z).mp hz
    have fit := safe (i+k) (List.mem_range.mpr (Nat.lt_succ_of_le hi))
    rw [rollingSumFull _ _ (by omega), Nat.add_sub_cancel] at fit
    exact fit
  unfold windowBest
  apply List.foldlRecOn
  · cases eq : windowSums xs k with
    | nil => exact show Fits 0 by unfold Fits; decide
    | cons x l => exact items x (by rw [eq]; exact List.mem_cons_self)
  · intro earlier kept value hv
    rcases choose earlier value with old | fresh
    · rwa [old]
    · rw [fresh]; exact items value hv

/-- Bound any sum of at most `width` readings. The bounds may be
    asymmetric or entirely on one side of zero. -/
private theorem shortSumFits (ys : List Int) (width lo hi : Int)
    (count : (ys.length : Int) ≤ width) (items : ∀ y ∈ ys, lo ≤ y ∧ y ≤ hi)
    (lower : -2147483648 ≤ width * lo) (upper : width * hi ≤ 2147483647) :
    Fits ys.sum := by
  have scale : ys.length * lo ≤ ys.sum ∧ ys.sum ≤ ys.length * hi := by
    clear count
    induction ys with
    | nil => simp
    | cons x xs ih =>
      have head := items x (by simp)
      have tail := ih (fun y mem => items y (List.mem_cons_of_mem _ mem))
      rw [List.length_cons, Int.natCast_add, Int.natCast_one, Int.add_mul,
        Int.add_mul, Int.one_mul, Int.one_mul, List.sum_cons]
      omega
  constructor
  · by_cases h : lo ≤ 0
    · exact Int.le_trans lower (Int.le_trans (Int.mul_le_mul_of_nonpos_right count h) scale.1)
    · have := Int.mul_nonneg (show 0 ≤ (ys.length : Int) by omega) (show 0 ≤ lo by omega)
      omega
  · by_cases h : 0 ≤ hi
    · exact Int.le_trans scale.2 (Int.le_trans (Int.mul_le_mul_of_nonneg_right count h) upper)
    · have := Int.mul_le_mul_of_nonpos_right (show 0 ≤ (ys.length : Int) by omega) (show hi ≤ 0 by omega)
      rw [Int.zero_mul] at this
      omega

/-- A sufficient condition independent of the stream length. The same
    bound covers the initial partial sums and the k−1 retained readings
    after eviction, before the incoming reading is added. -/
theorem windowRangeFits (xs : List Int) (width lo hi : Int) (positive : 0 < width)
    (items : ∀ x ∈ xs, lo ≤ x ∧ x ≤ hi)
    (lower : -2147483648 ≤ width * lo) (upper : width * hi ≤ 2147483647) :
    (∀ x ∈ xs, Fits x) ∧
    ∀ j d : Nat, j - width.toNat ≤ d → Fits ((xs.take j).drop d).sum := by
  constructor
  · intro x mem
    simpa only [List.sum_singleton] using shortSumFits [x] width lo hi
      (by simp; omega) (by simpa using items x mem) lower upper
  · intro j d small
    apply shortSumFits _ width lo hi _ _ lower upper
    · rw [List.length_drop, List.length_take]; omega
    · exact fun x mem => items x (List.mem_of_mem_take (List.mem_of_mem_drop mem))

private theorem windowCount (xs : List Int) (k : Nat) :
    (windowSums xs k).length = xs.length + 1 - k := by
  simp only [windowSums, List.length_map, List.length_range]

private theorem windowGet (xs : List Int) (k i : Nat) (h : i < (windowSums xs k).length) :
    (windowSums xs k)[i] = windowSum xs k i := by
  simp [windowSums, List.getElem_range]

def windowStart (xs : List Int) (k : Nat) (better : Int → Int → Bool) : Nat :=
  argIndex (windowSums xs k) better

/-- On a short input, the first unused window number is zero. -/
theorem windowStartShort (xs : List Int) (k : Nat) (better : Int → Int → Bool)
    (short : xs.length < k) : windowStart xs k better = 0 := by
  simp [windowStart, argIndex, windowSums, Nat.sub_eq_zero_of_le short]

private theorem windowStart_spec (xs : List Int) (k : Nat) (better : Int → Int → Bool)
    (R : Int → Nat → Int → Nat → Prop)
    (refl : ∀ x i, R x i x i)
    (trans : ∀ x i y j z m, R x i y j → R y j z m → R x i z m)
    (takeNew : ∀ x i y j, j < i → better x y = true → R x i y j)
    (keepOld : ∀ x i y j, j < i → ¬ better x y = true → R y j x i)
    (full : k ≤ xs.length) :
    let i := windowStart xs k better
    i + k ≤ xs.length ∧ ∀ j : Nat, j+k ≤ xs.length →
      R (windowSum xs k i) i (windowSum xs k j) j := by
  obtain ⟨hi, best⟩ := argIndex_spec (windowSums xs k) better R refl trans takeNew keepOld
    (by rw [windowCount]; omega)
  have size := windowCount xs k
  unfold windowStart
  refine ⟨by omega, ?_⟩
  intro j hj
  have compare := best j (by omega)
  rw [windowGet, windowGet] at compare
  exact compare

theorem windowStartFirst (xs : List Int) (k : Nat) (better : Int → Int → Bool)
    (full : k ≤ xs.length) : windowStart (xs.take k) k better = 0 := by
  rw [windowStart, windowSumsTake _ _ full, show k + 1 - k = 1 by omega]
  exact argIndexStart [windowSum xs k 0] better

/-- A later window replaces the incumbent only under the requested
    comparison, including ties. -/
theorem windowStartStep (xs : List Int) (k : Nat) (better : Int → Int → Bool)
    {j : Nat} (full : k ≤ j) (inside : j < xs.length) :
    windowStart (xs.take (j+1)) k better =
      if better (windowSum xs k (j+1-k)) (windowSum xs k (windowStart (xs.take j) k better))
      then j+1-k else windowStart (xs.take j) k better := by
  have prefixes : ∀ i ≤ xs.length,
      windowSums (xs.take i) k = (windowSums xs k).take (i + 1 - k) := by
    intro i le
    rw [windowSumsTake _ _ le, windowSums, ← List.map_take, List.take_range, Nat.min_eq_left (by omega)]
  have bound : j+1-k < (windowSums xs k).length := by rw [windowCount]; omega
  unfold windowStart
  rw [prefixes _ inside, prefixes _ (Nat.le_of_lt inside),
    show j+1+1-k = (j+1-k)+1 by omega, argIndexStep _ _ (by omega) bound,
    windowGet, windowGet]

/-- Resolve ties by the requested order on starts. -/
def windowBetter (maximum last : Bool) (x y : Int) : Bool :=
  if maximum then (if last then decide (x ≥ y) else decide (x > y))
  else if last then decide (x ≤ y) else decide (x < y)

/-- The chosen full window optimizes the sum. No equal-valued window
    has an earlier start for first ties or a later start for last ties. -/
theorem windowRank (xs : List Int) (k : Nat) (maximum last : Bool) (full : k ≤ xs.length) :
    let i := windowStart xs k (windowBetter maximum last)
    i + k ≤ xs.length ∧ ∀ j : Nat, j + k ≤ xs.length →
      (if maximum then windowSum xs k j ≤ windowSum xs k i
       else windowSum xs k i ≤ windowSum xs k j) ∧
      (windowSum xs k j = windowSum xs k i → if last then j ≤ i else i ≤ j) := by
  apply windowStart_spec xs k (windowBetter maximum last)
    (fun x i y j => (if maximum then y ≤ x else x ≤ y) ∧
      (y = x → if last then j ≤ i else i ≤ j)) _ _ _ _ full
  all_goals cases maximum <;> cases last <;> simp [windowBetter] <;> intros <;> omega

/-- Either tie convention recovers the same extremal value. -/
theorem windowStartBest (xs : List Int) (k : Nat) (maximum last : Bool)
    (full : k ≤ xs.length) :
    windowBest xs k (if maximum then max else min) =
      windowSum xs k (windowStart xs k (windowBetter maximum last)) := by
  let sums := windowSums xs k
  have usable : 0 < sums.length := by dsimp [sums]; rw [windowCount]; omega
  have selected := windowGet xs k _ (argIndexLt sums (windowBetter maximum last) usable)
  rw [windowStart, ← selected]
  cases maximum
  · exact headMin_argIndex sums usable last
  · exact headMax_argIndex sums usable last

/-- Every full window has a nonnegative starting offset. Reserve −1
    for inputs on which no such offset exists. -/
def windowIndex (xs : List Int) (k : Nat) (maximum last : Bool) : Int :=
  if xs.length < k then -1 else Int.ofNat (windowStart xs k (windowBetter maximum last))

theorem windowIndexFits (xs : List Int) (k : Nat) (maximum last : Bool)
    (size : xs.length ≤ 2147483647) : Fits (windowIndex xs k maximum last) := by
  unfold windowIndex Fits
  split
  · omega
  · have bound := (windowRank xs k maximum last (by omega)).1
    rw [Int.ofNat_eq_natCast]
    omega

theorem windowIndexShort (xs : List Int) (k : Nat) (maximum last : Bool)
    (short : xs.length < k) : windowIndex xs k maximum last = -1 := by
  rw [windowIndex, ite_eq_left short]

theorem windowIndexMissing_iff (xs : List Int) (k : Nat) (maximum last : Bool) :
    windowIndex xs k maximum last = -1 ↔ xs.length < k := by
  simp only [windowIndex, Int.ofNat_eq_natCast]
  split <;> omega

theorem windowIndexFull (xs : List Int) (k : Nat) (maximum last : Bool)
    (full : k ≤ xs.length) :
    windowIndex xs k maximum last = (windowStart xs k (windowBetter maximum last) : Int) := by
  rw [windowIndex, ite_eq_right (Nat.not_lt_of_ge full), Int.ofNat_eq_natCast]

theorem windowIndexFill (xs : List Int) (k : Nat) (maximum last : Bool)
    {j : Nat} (early : j+1 < k) : windowIndex (xs.take (j+1)) k maximum last = -1 :=
  windowIndexShort _ _ _ _ (Nat.lt_of_le_of_lt (List.length_take_le _ _) early)

theorem windowIndexStart (xs : List Int) (k : Nat) (maximum last : Bool)
    (full : k ≤ xs.length) : windowIndex (xs.take k) k maximum last = 0 := by
  rw [windowIndex, List.length_take_of_le full, ite_eq_right (Nat.lt_irrefl _), windowStartFirst _ _ _ full]
  rfl

theorem windowIndexFirst (xs : List Int) (k : Nat) (maximum last : Bool)
    {j : Nat} (first : j+1 = k) (inside : j < xs.length) :
    windowIndex (xs.take (j+1)) k maximum last = 0 := by
  subst k
  exact windowIndexStart _ _ _ _ inside

/-- The incumbent sum in a prefix is unchanged by extending the input
    beyond that prefix. This permits the index and value to be tracked
    by separate locals in the loop invariant. -/
theorem windowIndexStep (xs : List Int) (k : Nat) (maximum last : Bool)
    {j : Nat} (full : k ≤ j) (inside : j < xs.length) :
    windowIndex (xs.take (j+1)) k maximum last =
      if windowBetter maximum last (rollingSum xs k (j+1))
        (windowBest (xs.take j) k (if maximum then max else min))
      then (↑(j+1-k) : Int) else windowIndex (xs.take j) k maximum last := by
  have size := List.length_take_of_le (Nat.le_of_lt inside)
  have ready : k ≤ (xs.take j).length := by rwa [size]
  have bound := (windowRank (xs.take j) k maximum last ready).1
  have best := windowStartBest (xs.take j) k maximum last ready
  rw [windowSum, List.drop_take, List.take_take, Nat.min_eq_left (by omega)] at best
  rw [windowIndex, windowIndex, List.length_take_of_le inside, size,
    ite_eq_right (show ¬ j+1 < k by omega), ite_eq_right (Nat.not_lt_of_ge full),
    windowStartStep _ _ _ full inside, rollingSumFull _ _ (by omega), best]
  unfold windowSum
  split <;> rfl

/-- Relate the mathematical start index to the signed C++ update. -/
theorem windowIndexOffset (j : Nat) (width : Int) (positive : 0 < width)
    (full : width.toNat ≤ j+1) :
    (↑(j+1-width.toNat) : Int) = (j : Int) + 1 - width := by omega

/-- The saved position follows the same three phases as the rolling
    extremum. In the last phase only the selected tie rule can replace it. -/
theorem windowIndexPrefixStep (xs : List Int) (k : Nat) (maximum last : Bool)
    {j : Nat} (inside : j < xs.length) :
    windowIndex (xs.take (j+1)) k maximum last =
      if j+1 < k then -1 else if j+1 = k then 0
      else if windowBetter maximum last (rollingSum xs k (j+1))
        (windowBest (xs.take j) k (if maximum then max else min))
      then (↑(j+1-k) : Int) else windowIndex (xs.take j) k maximum last := by
  split
  · exact windowIndexFill _ _ _ _ ‹_›
  split
  · exact windowIndexFirst _ _ _ _ ‹_› inside
  · exact windowIndexStep _ _ _ _ (by omega) inside

end Theseus.Framework.Buffer.Scalar
