import Theseus.Terminal.QueryExamples

/-! Every sample compares its current element with the preceding element.
    The key supplies the predecessor of the first element. -/
namespace Theseus.Terminal.Query.Transitions

open CountWhere (Op transitions)

/-- The six generated predicates, with predecessor first in each pair. -/
def comparison (op : Op) (pair : Int × Int) : Bool :=
  match op with
  | .eq => decide (pair.2 = pair.1)
  | .ne => decide (pair.2 ≠ pair.1)
  | .lt => decide (pair.2 < pair.1)
  | .le => decide (pair.2 ≤ pair.1)
  | .gt => decide (pair.2 > pair.1)
  | .ge => decide (pair.2 ≥ pair.1)

-- Pin the operand order in the emitted Lean as well as in the predictor.
#guard transitionModes.map Operation.objective == ([">","<","=","≠","≥","≤"].map fun op =>
  s!"((key :: xs).zip xs).countP (fun pair => decide (pair.2 {op} pair.1))")

theorem transitions_eq (op : Op) (xs : List Int) (key : Int) :
    transitions op xs key = ((key :: xs).zip xs).countP (comparison op) := by
  apply List.countP_congr
  rintro ⟨prev, curr⟩ _
  simp only [CountWhere.matches, List.all_cons, List.all_nil, Bool.and_true]
  cases op with
  | eq => change (curr == prev) = true ↔ decide (curr = prev) = true; simp
  | ne => change (curr != prev) = true ↔ decide (curr ≠ prev) = true; simp
  | lt | le | gt | ge => rfl

theorem transition_answer (op : Op) (xs : List Int) (key : Int) :
    (Operation.transition op).answer xs key =
      some (((key :: xs).zip xs).countP (comparison op) : Int) := by
  rw [← transitions_eq]
  rfl

theorem transition_bound (op : Op) (xs : List Int) (key : Int) :
    transitions op xs key ≤ xs.length := by
  rw [transitions_eq]
  exact Nat.le_trans List.countP_le_length (by simp)

/-- The last reading of a completed batch is the seed of the next one.
    With an empty first batch, keep the initial seed. -/
theorem transitions_append (op : Op) (xs ys : List Int) (key : Int) :
    transitions op (xs ++ ys) key =
      transitions op xs key + transitions op ys (xs.getLastD key) := by
  unfold transitions
  induction xs generalizing key with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.countP_cons, List.getLastD_cons]
    rw [ih x, Nat.add_right_comm]

/-- One rise, four ties and two falls yield all six nonempty proper subset sums. -/
theorem transition_question_separates :
    let answers := transitionModes.map fun op => op.answer transitionProbe.1 transitionProbe.2
    transitionProbe.1.length = 7 ∧ answers.Nodup ∧
      answers = [some 1, some 2, some 4, some 3, some 5, some 6] := by
  decide

private theorem partition (pairs : List (Int × Int)) :
    let n := fun op => pairs.countP (comparison op)
    n .eq + n .lt + n .gt = pairs.length ∧
    n .ne = n .lt + n .gt ∧ n .le = n .lt + n .eq ∧ n .ge = n .gt + n .eq := by
  induction pairs with
  | nil => simp
  | cons pair pairs ih =>
    rcases pair with ⟨prev,curr⟩
    simp only [List.countP_cons, List.length_cons, comparison, decide_eq_true_eq]
    grind

/-- No single shorter sample separates all six comparison modes, even
    with an arbitrary integer seed and unrestricted integer elements. -/
theorem transition_question_minimal (xs : List Int) (key : Int)
    (separates : (transitionModes.map fun op => op.answer xs key).Nodup) :
    7 ≤ xs.length := by
  have sums := partition ((key :: xs).zip xs)
  simp [transitionModes, transition_answer, Int.ofNat_inj] at separates
  simp only [List.length_zip, List.length_cons, Nat.min_eq_right (Nat.le_succ _)] at sums
  omega

/-- Removing the first reading and using it as the predecessor leaves
    exactly the internal pairs. This also pins the operand order. -/
theorem pair_count_cons (op : Op) (x : Int) (xs : List Int) (key : Int) :
    (Operation.pairCount op).answer (x :: xs) key = (Operation.transition op).answer xs x := rfl

#guard pairCountModes.map Operation.objective == ([">","<","=","≠","≥","≤"].map fun op =>
  s!"(xs.zip xs.tail).countP (fun pair => decide (pair.2 {op} pair.1))")

theorem pair_question_separates :
    let answers := pairCountModes.map fun op => op.answer pairCountProbe 0
    pairCountProbe.length = 8 ∧ answers.Nodup ∧
      answers = [some 1, some 2, some 4, some 3, some 5, some 6] := by
  decide

theorem pair_question_minimal (xs : List Int)
    (separates : (pairCountModes.map fun op => op.answer xs 0).Nodup) :
    8 ≤ xs.length := by
  cases xs with
  | nil => exact absurd separates (by decide)
  | cons x xs => exact Nat.succ_le_succ (transition_question_minimal xs x separates)

end Theseus.Terminal.Query.Transitions
