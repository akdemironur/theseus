import Theseus.Terminal.QueryExamples

/-! A question supplies a list and a key. Its answer includes the possibility
    that the list is outside the intended domain. -/
namespace Theseus.Terminal.Query.Interview

private theorem countBefore (xs : List Int) (key : Int) (sorted : xs.Pairwise (· ≤ ·)) :
    xs.countP (· < key) = xs.findIdx (key ≤ ·) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    by_cases h : x < key
    · simp [List.findIdx_cons, h, Int.not_le.mpr h, ih tail]
    · simp [List.findIdx_cons, h, Int.not_lt.mp h]
      exact fun y hy => Int.le_trans (Int.not_lt.mp h) (head y hy)

theorem one_insufficient (xs : List Int) (key : Int) :
    ¬ Function.Injective (predict xs key) := by
  intro inj
  by_cases sorted : xs.Pairwise (· ≤ ·)
  · have collision : predict xs key .lt = predict xs key .lower := by
      simp [predict, Kind.sorted, guard, sorted, countBefore xs key sorted]
    cases inj collision
  · have collision : predict xs key .lower = predict xs key .upper := by
      simp [predict, guard, sorted, show Kind.lower.sorted = true by rfl,
        show Kind.upper.sorted = true by rfl]
      rfl
    cases inj collision

theorem two_suffice :
    Function.Injective (fun k => (predict [0, -1, -1] 0 k, predict [0, 1] 0 k)) := by
  intro a b h
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

end Theseus.Terminal.Query.Interview
