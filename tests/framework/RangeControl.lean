import Body

namespace Campaign

/-- One active cell refutes the proposed invariant that the range still
    equals its input after each iteration of the clearing pass. -/
theorem badPreservation : ¬ (∀ (xs : List Int) (k : Nat), k+1 ≤ xs.length →
    blank xs (k+1) = xs → (blank xs (k+1)).set k 0 = xs) := by
  intro all
  have impossible := all [7] 0 (by decide) rfl
  exact (by decide : ([0] : List Int) ≠ [7]) impossible

end Campaign
