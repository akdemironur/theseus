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

-- The claim suffix alone cannot pin a query across a change of App.program.
-- Round-trip the actual generator, including every argument order.
#guard kinds.all fun kind =>
  let a := ".ptr a"
  let n := ".num xs.length"
  let k := ".num key"
  [[a,n,k], [a,k,n], [n,a,k], [n,k,a], [k,a,n], [k,n,a]].all fun order =>
    generatedSpec (renderSpec ⟨kind, []⟩ 5 (String.intercalate ", " order))

private def sampled : String :=
  let rows : List Sample := [⟨[], 0, some 0⟩, ⟨[-3,-3,1], -3, some 0⟩, ⟨[1,0], 0, none⟩]
  renderSpec ⟨.lower, rows⟩ 6 ".num key, .ptr a, .num xs.length"

#guard generatedSpec sampled
#guard !generatedSpec (sampled.replace "xs.findIdx" "program.funcs.length + xs.findIdx")
#guard !generatedSpec (sampled.replace "xs.length ≤" "0 < program.funcs.length ∧ xs.length ≤")
#guard !generatedSpec (sampled.replace ".num key," ".num xs.length,")
#guard !generatedSpec (sampled.replace "privateSlots : Nat := 6" "privateSlots : Nat := 3")
#guard !generatedSpec (sampled.replace "Audit.sample1" "Audit.sample4")
#guard !generatedSpec (sampled ++ "\n")

end Theseus.Terminal.Query.Interview
