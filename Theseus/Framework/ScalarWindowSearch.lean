import Theseus.Framework.ScalarStops
import Theseus.Framework.ScalarWindow

/-! The loop tests a rolling sum after reading element i. The public
    result is the start of the first matching full window. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

def windowHit (xs : List Int) (k : Nat) (hit : Int → Bool) (i : Nat) : Bool :=
  decide (k ≤ i + 1) && hit (rollingSum xs k (i + 1))

def windowStop (xs : List Int) (k : Nat) (hit : Int → Bool) : Nat :=
  (List.range xs.length).findIdx (windowHit xs k hit)

def windowAnswer (xs : List Int) (k : Nat) (hit : Int → Bool) : Int :=
  let i := windowStop xs k hit
  if i < xs.length then (i : Int) + 1 - (k : Int) else -1

/-- The cursor counts readings. A successful result counts window starts. -/
theorem Finishes.windowIndex {p : Program} {c : View} {ρ : Env} {n cost : Nat} {code : Code}
    (k : Nat) (hit : Int → Bool)
    (run : StopsOn p c ρ n cost code (List.range c.xs.length) (windowHit c.xs k hit)
      (fun j => if j < c.xs.length then (j : Int) + 1 - (k : Int) else -1)) :
    Finishes p c ρ n cost code (windowAnswer c.xs k hit) := run

theorem windowStop_lt (xs : List Int) (k : Nat) (hit : Int → Bool)
    (found : windowAnswer xs k hit ≠ -1) : windowStop xs k hit < xs.length := by
  simp only [windowAnswer] at found
  split at found <;> first | assumption | contradiction

private theorem windowStop_eq (xs : List Int) (k : Nat) (hit : Int → Bool) {i : Nat}
    (inside : i < xs.length) :
    windowStop xs k hit = i ↔ windowHit xs k hit i = true ∧
      ∀ j < i, windowHit xs k hit j = false := by
  rw [windowStop, List.findIdx_eq (by rwa [List.length_range])]
  simp only [List.getElem_range]

theorem windowAnswerFits (xs : List Int) (k : Nat) (hit : Int → Bool)
    (limit : xs.length ≤ 2147483647) : Fits (windowAnswer xs k hit) := by
  simp only [Fits, windowAnswer]
  split
  · next inside =>
    have reached := ((windowStop_eq xs k hit inside).mp rfl).1
    have full := of_decide_eq_true (Bool.and_eq_true_iff.mp reached).1
    omega
  · omega

/-- The end index corresponding to a complete window starting at j
    is j + k - 1. Positivity keeps that subtraction exact. -/
private theorem windowHit_start (xs : List Int) (k : Nat) (hit : Int → Bool)
    (positive : 0 < k) (j : Nat) :
    windowHit xs k hit (j + k - 1) = hit (windowSum xs k j) := by
  rw [windowHit, Nat.sub_add_cancel (by omega), rollingSumFull _ _ (by omega),
    Nat.add_sub_cancel, decide_eq_true (by omega), Bool.true_and]

theorem windowAnswer_spec (xs : List Int) (k : Nat) (hit : Int → Bool) (positive : 0 < k) :
    (windowAnswer xs k hit = -1 ∧ ∀ j : Nat, j + k ≤ xs.length → hit (windowSum xs k j) = false) ∨
    ∃ i : Nat, i + k ≤ xs.length ∧ windowAnswer xs k hit = i ∧
      hit (windowSum xs k i) = true ∧ ∀ j < i, hit (windowSum xs k j) = false := by
  simp only [windowAnswer]
  split
  · next inside =>
    obtain ⟨reached, prior⟩ := (windowStop_eq xs k hit inside).mp rfl
    obtain ⟨full, yes⟩ := Bool.and_eq_true_iff.mp reached
    have ready := of_decide_eq_true full
    rw [rollingSumFull _ _ ready] at yes
    refine .inr ⟨windowStop xs k hit + 1 - k, by omega, by omega, yes, ?_⟩
    intro j earlier
    rw [← windowHit_start xs k hit positive]
    exact prior _ (by omega)
  · next exhausted =>
    refine .inl ⟨rfl, ?_⟩
    intro j full
    rw [← windowHit_start xs k hit positive]
    have earlier : j + k - 1 < windowStop xs k hit := by omega
    simpa only [List.getElem_range] using List.not_of_lt_findIdx earlier

theorem windowAnswer_miss_iff (xs : List Int) (k : Nat) (hit : Int → Bool) (positive : 0 < k) :
    windowAnswer xs k hit = -1 ↔ ∀ j : Nat, j + k ≤ xs.length → hit (windowSum xs k j) = false := by
  rcases windowAnswer_spec xs k hit positive with ⟨miss, all⟩ | ⟨i, full, found, yes, _⟩
  · exact ⟨fun _ => all, fun _ => miss⟩
  · constructor
    · intro miss; omega
    · intro all
      exact (Bool.false_ne_true ((all i full).symm.trans yes)).elim

/-- After a hit, an arbitrary suffix changes neither the start returned
    to the caller nor the final index at which arithmetic was performed. -/
theorem windowExtend (xs ys : List Int) (k : Nat) (hit : Int → Bool)
    (found : windowAnswer xs k hit ≠ -1) :
    windowAnswer (xs ++ ys) k hit = windowAnswer xs k hit ∧
    windowStop (xs ++ ys) k hit = windowStop xs k hit := by
  have inside := windowStop_lt xs k hit found
  have longer : windowStop xs k hit < (xs ++ ys).length := by rw [List.length_append]; omega
  have same (i : Nat) (hi : i < xs.length) :
      windowHit (xs ++ ys) k hit i = windowHit xs k hit i := by
    rw [windowHit, rollingSum, List.take_append_of_le_length hi]
    rfl
  have stop : windowStop (xs ++ ys) k hit = windowStop xs k hit := by
    obtain ⟨yes, prior⟩ := (windowStop_eq xs k hit inside).mp rfl
    apply (windowStop_eq _ k hit longer).mpr
    exact ⟨(same _ inside).trans yes, fun j hj => (same j (by omega)).trans (prior j hj)⟩
  exact ⟨by simp only [windowAnswer, stop, ite_eq_left longer, ite_eq_left inside], stop⟩

end Theseus.Framework.Buffer.Scalar
