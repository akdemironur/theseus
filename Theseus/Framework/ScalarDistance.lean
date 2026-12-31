import Theseus.Framework.ScalarSuffix

/-! Absolute distances from a fixed reference or between successive readings.
    In the latter case, the key is the last reading of the previous batch. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

def distanceTotal (xs : List Int) (key : Int) (variation : Bool) : Int :=
  let ds := if variation then List.zipWith (· - ·) xs (key :: xs) else xs.map (· - key)
  (ds.map fun d => max d (-d)).sum

theorem distanceNil (key : Int) (variation : Bool) :
    distanceTotal [] key variation = 0 := by
  cases variation <;> rfl

private theorem distanceCons (x : Int) (xs : List Int) (key : Int) (variation : Bool) :
    distanceTotal (x :: xs) key variation =
      max (x - key) (key - x) + distanceTotal xs (if variation then x else key) variation := by
  cases variation <;> simp [distanceTotal, Int.neg_sub]

/-- Only the variation mode needs the last reading across a batch boundary. -/
theorem distanceAppend (xs ys : List Int) (key : Int) (variation : Bool) :
    distanceTotal (xs ++ ys) key variation = distanceTotal xs key variation +
      distanceTotal ys (if variation then xs.getLastD key else key) variation := by
  induction xs generalizing key with
  | nil => simp [distanceNil]
  | cons x xs ih =>
    rw [List.cons_append, distanceCons, distanceCons, ih, List.getLastD_cons, Int.add_assoc]
    cases variation <;> rfl

theorem distanceStep (xs : List Int) (key : Int) (variation : Bool)
    {j : Nat} (h : j < xs.length) :
    let ref := if variation then (xs.take j).getLastD key else key
    distanceTotal (xs.take (j+1)) key variation =
      distanceTotal (xs.take j) key variation + max (xs[j] - ref) (ref - xs[j]) := by
  rw [List.take_succ_eq_append_getElem h, distanceAppend, distanceCons, distanceNil, Int.add_zero]

theorem distanceNonneg (xs : List Int) (key : Int) (variation : Bool) :
    0 ≤ distanceTotal xs key variation := by
  induction xs generalizing key with
  | nil => simp [distanceNil]
  | cons x xs ih =>
    rw [distanceCons]
    have := ih (if variation then x else key)
    omega

theorem distancePrefix (xs : List Int) (key : Int) (variation : Bool) (j : Nat) :
    distanceTotal (xs.take j) key variation ≤ distanceTotal xs key variation := by
  have eq := distanceAppend (xs.take j) (xs.drop j) key variation
  rw [List.take_append_drop] at eq
  have := distanceNonneg (xs.drop j) (if variation then (xs.take j).getLastD key else key) variation
  omega

theorem distancePrefixMono (xs : List Int) (key : Int) (variation : Bool) {i j : Nat}
    (h : i ≤ j) : distanceTotal (xs.take i) key variation ≤ distanceTotal (xs.take j) key variation := by
  simpa only [List.take_take, Nat.min_eq_left h] using distancePrefix (xs.take j) key variation i

theorem distanceZero_iff (xs : List Int) (key : Int) (variation : Bool) :
    distanceTotal xs key variation = 0 ↔ ∀ x ∈ xs, x = key := by
  induction xs with
  | nil => simp [distanceNil]
  | cons x xs ih =>
    rw [distanceCons, List.forall_mem_cons]
    have tail := distanceNonneg xs (if variation then x else key) variation
    constructor
    · intro total
      have first : x = key := by omega
      subst x
      simp only [ite_self] at total
      exact ⟨rfl, ih.mp (by omega)⟩
    · rintro ⟨rfl, rest⟩
      simp [ih.mpr rest]

theorem distanceShift (xs : List Int) (key : Int) (variation : Bool) (offset : Int) :
    distanceTotal (xs.map (· + offset)) (key + offset) variation =
      distanceTotal xs key variation := by
  induction xs generalizing key with
  | nil => simp [distanceNil]
  | cons x xs ih =>
    rw [List.map_cons, distanceCons, distanceCons,
      show (if variation then x + offset else key + offset) =
        (if variation then x else key) + offset by split <;> rfl, ih]
    omega

/-- The total dominates the distance between any two readings, including
    the opening reference. In particular it bounds both rises and drops. -/
theorem distanceBound (xs : List Int) (key : Int) (variation : Bool) (x y : Int)
    (hx : x ∈ key :: xs) (hy : y ∈ key :: xs) :
    max (x - y) (y - x) ≤ distanceTotal xs key variation := by
  induction xs generalizing key x y with
  | nil => simp at hx hy; simp [hx, hy, distanceNil]
  | cons a xs ih =>
    let pivot := if variation then a else key
    let extra := if variation then key else a
    have split (z : Int) (hz : z ∈ key :: a :: xs) : z = extra ∨ z ∈ pivot :: xs := by
      simp only [List.mem_cons] at hz ⊢
      cases variation
      · exact or_left_comm.mp hz
      · exact hz
    rw [distanceCons]
    change _ ≤ max (a - key) (key - a) + distanceTotal xs pivot variation
    have nonneg := distanceNonneg xs pivot variation
    have gap : max (pivot - extra) (extra - pivot) = max (a - key) (key - a) := by
      dsimp [pivot, extra]; split <;> omega
    rcases split x hx with rfl | left <;> rcases split y hy with rfl | right
    · omega
    · have := ih pivot pivot y List.mem_cons_self right
      omega
    · have := ih pivot x pivot left List.mem_cons_self
      omega
    · have := ih pivot x y left right
      omega

/-- Nonnegative increments make the final bound necessary and sufficient
    for every partial total, including the initial zero. -/
theorem distanceSafe_iff (xs : List Int) (key : Int) (variation : Bool) :
    (∀ j ∈ List.range (xs.length+1), Fits (distanceTotal (xs.take j) key variation)) ↔
      distanceTotal xs key variation ≤ 2147483647 := by
  constructor
  · intro safe
    simpa only [List.take_length] using (safe xs.length (List.mem_range.mpr (by omega))).2
  · intro safe j _
    have nonneg := distanceNonneg (xs.take j) key variation
    have prefixBound := distancePrefix xs key variation j
    unfold Fits
    omega

/-- Both orientations of the signed subtraction and the subsequent
    addition are representable under a single bound on the final total. -/
theorem distanceStepFits (xs : List Int) (key : Int) (variation : Bool)
    (safe : distanceTotal xs key variation ≤ 2147483647) {j : Nat} (h : j < xs.length) :
    let ref := if variation then (xs.take j).getLastD key else key
    Fits (xs[j] - ref) ∧ Fits (ref - xs[j]) ∧
      Fits (distanceTotal (xs.take j) key variation + max (xs[j] - ref) (ref - xs[j])) := by
  have before := distanceNonneg (xs.take j) key variation
  have after := distancePrefix xs key variation (j+1)
  rw [distanceStep _ _ _ h] at after
  unfold Fits
  omega

/-- Every reading, including the initial reference, lies in one band.
    Each step can contribute at most the width of that band. -/
theorem distanceBudget (xs : List Int) (key lo hi : Int) (variation : Bool)
    (items : ∀ x ∈ key :: xs, lo ≤ x ∧ x ≤ hi) :
    distanceTotal xs key variation ≤ (xs.length : Int) * (hi - lo) := by
  induction xs generalizing key with
  | nil => simp [distanceNil]
  | cons x xs ih =>
    have level := items key List.mem_cons_self
    have reading := items x (by simp)
    have tail := ih (if variation then x else key) (by
      intro y hy
      rcases List.mem_cons.mp hy with rfl | mem
      · split <;> assumption
      · exact items y (by simp [mem]))
    rw [distanceCons, List.length_cons, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul]
    omega

end Theseus.Framework.Buffer.Scalar
