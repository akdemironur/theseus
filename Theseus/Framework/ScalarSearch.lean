import Theseus.Framework.ScalarRead

/-! Linear searches need only a prefix of misses. The second operand of
    a short-circuit guard is read only while the current index is valid. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

theorem firstAt {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (inside : i < xs.length) (before : i ≤ xs.findIdx p) :
    p xs[i] = false ↔ i < xs.findIdx p := by
  rw [List.lt_findIdx_iff]
  constructor
  · intro miss
    refine ⟨inside, ?_⟩
    intro j le
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · exact miss
    · exact List.not_of_lt_findIdx (Nat.lt_of_lt_of_le lt before)
  · rintro ⟨_, all⟩
    exact all i (Nat.le_refl _)

/-- The distance to the first match is positive precisely when the loop
    reads an element and the right operand reports a miss. -/
theorem Reads.scan {p : Program} {c : View} {ρ : Env} {i : Info} {l r : Expr}
    {pred : Int → Bool} {j : Nat} (before : j ≤ c.xs.findIdx pred)
    (bound : Reads p c ρ l (boolean (decide (j < c.xs.length))))
    (miss : ∀ h : j < c.xs.length, Reads p c ρ r (boolean (decide (pred c.xs[j] = false)))) :
    Reads p c ρ (.binary i "&&" l r) (boolean (decide (0 < c.xs.findIdx pred - j))) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  let branch := Instr.choose i [.eval r] [.push (.num 0)]
  refine To.step (u := .live (.eval l :: branch :: k) vs cur) rfl rfl ?_
  refine (bound.eval frame _ _).trans ?_
  by_cases inside : j < c.xs.length
  · have same : (0 < c.xs.findIdx pred - j) ↔ pred c.xs[j] = false :=
      Nat.sub_pos_iff_lt.trans (firstAt pred c.xs j inside before).symm
    rw [decide_eq_true inside, decide_eq_decide.mpr same]
    exact (To.choose (b := true) rfl).trans ((miss inside).eval frame _ _)
  · have done : ¬0 < c.xs.findIdx pred - j := by
      have := List.findIdx_le_length (xs := c.xs) (p := pred)
      omega
    rw [decide_eq_false inside, decide_eq_false done]
    exact (To.choose (b := false) rfl).trans (Segment.one rfl rfl)

-- Both comparisons are known safe at this index. The short-circuit
-- machine still visits the right operand only on the required branch.
variable {p : Program} {c : View} {ρ : Env} {i : Info} {l r : Expr}
  {P Q : Prop} [Decidable P] [Decidable Q]

/-- Transport a read along an independently established equivalence.
    The source expression and its execution remain unchanged. -/
theorem Reads.rephrase (same : P ↔ Q)
    (read : Reads p c ρ l (boolean (decide P))) :
    Reads p c ρ l (boolean (decide Q)) := by
  rw [← decide_eq_decide.mpr same]
  exact read

theorem Reads.negate (test : Reads p c ρ l (boolean (decide P))) :
    Reads p c ρ (.unary i "!" false l) (boolean (decide (¬ P))) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  refine To.step (u := .live (.eval l :: .unary i "!" false :: k) vs cur) rfl rfl ?_
  refine (test.eval frame _ _).trans ?_
  rw [decide_not]
  cases decide P <;> exact Segment.one rfl rfl

theorem Reads.both (left : Reads p c ρ l (boolean (decide P)))
    (right : Reads p c ρ r (boolean (decide Q))) :
    Reads p c ρ (.binary i "&&" l r) (boolean (decide (P ∧ Q))) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  let branch := Instr.choose i [.eval r] [.push (.num 0)]
  refine To.step (u := .live (.eval l :: branch :: k) vs cur) rfl rfl ?_
  refine (left.eval frame _ _).trans ?_
  by_cases h : P
  · have same : P ∧ Q ↔ Q := ⟨And.right, fun q => ⟨h, q⟩⟩
    rw [decide_eq_true h, decide_eq_decide.mpr same]
    exact (To.choose (b := true) rfl).trans (right.eval frame _ _)
  · have stop : ¬(P ∧ Q) := fun pq => h pq.1
    rw [decide_eq_false h, decide_eq_false stop]
    exact (To.choose (b := false) rfl).trans (Segment.one rfl rfl)

theorem Reads.either (left : Reads p c ρ l (boolean (decide P)))
    (right : Reads p c ρ r (boolean (decide Q))) :
    Reads p c ρ (.binary i "||" l r) (boolean (decide (P ∨ Q))) := by
  rintro _ cur _ frame ⟨rfl, _⟩ k vs
  let branch := Instr.choose i [.push (.num 1)] [.eval r]
  refine To.step (u := .live (.eval l :: branch :: k) vs cur) rfl rfl ?_
  refine (left.eval frame _ _).trans ?_
  by_cases h : P
  · have stop : P ∨ Q := Or.inl h
    rw [decide_eq_true h, decide_eq_true stop]
    exact (To.choose (b := true) rfl).trans (Segment.one rfl rfl)
  · have same : P ∨ Q ↔ Q := ⟨fun pq => pq.resolve_left h, Or.inr⟩
    rw [decide_eq_false h, decide_eq_decide.mpr same]
    exact (To.choose (b := false) rfl).trans (right.eval frame _ _)

end Theseus.Framework.Buffer.Scalar
