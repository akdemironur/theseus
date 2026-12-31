import Theseus.Framework.ScalarStops
import Theseus.Terminal.QueryExamples

namespace Theseus.Terminal.Query.OrderFlags

open Theseus.Framework.Buffer.Scalar

theorem binary (op : CountWhere.Op) (every : Bool) (xs : List Int) (key : Int) :
    (Operation.order op every).answer xs key = some 0 ∨
    (Operation.order op every).answer xs key = some 1 := by
  have bit (b : Bool) : some (b.toNat : Int) = some 0 ∨ some (b.toNat : Int) = some 1 := by
    cases b <;> decide
  exact bit _

private theorem flag_iff (b : Bool) : some (b.toNat : Int) = some 1 ↔ b = true := by
  cases b <;> decide

theorem sorted_iff (xs : List Int) (key : Int) :
    (Operation.order .le true).answer xs key = some 1 ↔ xs.Pairwise (· ≤ ·) :=
  (flag_iff _).trans (adjacent_iff_pairwise (· ≤ ·) Int.le_trans xs)

theorem strictly_sorted_iff (xs : List Int) (key : Int) :
    (Operation.order .lt true).answer xs key = some 1 ↔ xs.Pairwise (· < ·) :=
  (flag_iff _).trans (adjacent_iff_pairwise (· < ·) Int.lt_trans xs)

theorem descending_iff (xs : List Int) (key : Int) :
    (Operation.order .ge true).answer xs key = some 1 ↔ xs.Pairwise (· ≥ ·) :=
  (flag_iff _).trans (adjacent_iff_pairwise (· ≥ ·) (fun h k => Int.le_trans k h) xs)

theorem strictly_descending_iff (xs : List Int) (key : Int) :
    (Operation.order .gt true).answer xs key = some 1 ↔ xs.Pairwise (· > ·) :=
  (flag_iff _).trans (adjacent_iff_pairwise (· > ·) (fun h k => Int.lt_trans k h) xs)

-- Inequality lacks transitivity. Equal values can recur after a gap.
#guard (Operation.order .ne true).answer [1,2,1] 0 == some 1
example : ¬([1,2,1] : List Int).Pairwise (· ≠ ·) := by decide

/-- Follow both possible answers until only one contract remains. -/
def separates (choose : List Operation → List Int) : Nat → List Operation → Bool
  | 0, options => options.length ≤ 1
  | n+1, options =>
    if options.length ≤ 1 then true else
    let xs := choose options
    let (yes, no) := options.partition (fun op => op.answer xs 0 == some 1)
    separates choose n yes && separates choose n no

private theorem capacity (choose : List Operation → List Int) (n : Nat) (options : List Operation)
    (success : separates choose n options) : options.length ≤ 2^n := by
  induction n generalizing options with
  | zero => simpa [separates] using success
  | succ n ih =>
    by_cases done : options.length ≤ 1
    · exact Nat.le_trans done (Nat.two_pow_pos _)
    let p := fun op : Operation => op.answer (choose options) 0 == some 1
    have branches : separates choose n (options.filter p) ∧ separates choose n (options.filter (!p ·)) := by
      simpa [separates, done, p, Function.comp_def] using success
    have yes := ih _ branches.1
    have no := ih _ branches.2
    rw [List.length_eq_countP_add_countP p, List.countP_eq_length_filter,
      List.countP_eq_length_filter, Nat.pow_succ]
    simp only [decide_not, Bool.decide_eq_true]
    omega

/-- Three binary answers distinguish at most eight contracts. -/
theorem three_insufficient (choose : List Operation → List Int) :
    ¬separates choose 3 orderModes := by
  intro h
  have bound : 12 ≤ 8 := capacity choose 3 orderModes h
  omega

#guard orderModes.length == 12 && separates orderQuestion 4 orderModes

/-- The combined interview also admits counts, positions and runs. Replay the
    actual policy for each intended operation, including nonbinary answers. -/
private def selects (target : Operation) : Nat → List Operation → Bool
  | 0, options => options.length == 1
  | n+1, options =>
    if options.length == 1 then true else
    let xs := neighborQuestion options
    let answer := target.answer xs 0
    xs.length <= 3 && selects target n (options.filter (fun op => op.answer xs 0 == answer))

#guard neighborModes.length == 36 && neighborModes.all fun op => selects op 4 neighborModes
-- Without a mixed triple, a run that starts late always looks like a prefix.
#guard (neighborModes.map fun op =>
    [[], [0,0,0], [0,1,2], [2,1,0]].map (fun xs => op.answer xs 0)).eraseDups.length == 30

/-- Every input with at most two elements has at most one pair.
    Such examples can never separate a rise count from a rise flag. -/
theorem two_elements_insufficient (xs : List Int) (key : Int) (short : xs.length ≤ 2) :
    (Operation.pairCount .gt).answer xs key = (Operation.order .lt false).answer xs key := by
  match xs with
  | [] | [_] => rfl
  | [a,b] =>
    simp [Operation.answer, CountWhere.pairCount, CountWhere.orderFlag, CountWhere.matches]
    have bit (q : Bool) : ((if q then 1 else 0 : Nat) : Int) = (q.toNat : Int) := by
      cases q <;> rfl
    exact bit (decide (a < b))
  | _ :: _ :: _ :: _ => simp at short

end Theseus.Terminal.Query.OrderFlags
