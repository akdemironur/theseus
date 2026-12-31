import Theseus.Terminal.QueryExamples

namespace Theseus.Terminal.Query.Adjacent
open CountWhere (Op)

private def accepts (op : Op) (x y : Int) : Bool :=
  match op with
  | .eq => x == y
  | .ne => x != y
  | .lt => x < y
  | .le => x ≤ y
  | .gt => x > y
  | .ge => x ≥ y

private theorem leftZero (op : Op) (right : Bool) (x y key : Int) (xs : List Int) :
    (Operation.adjacent op right).answer (x :: y :: xs) key = some 0 ↔
      right = false ∧ accepts op x y := by
  let pairs := (x :: y :: xs).zip (y :: xs)
  let j := pairs.findIdx fun pair => accepts op pair.1 pair.2
  change some ((if j < pairs.length then (if right then j + 1 else j)
                else xs.length + 2 : Nat) : Int) = some 0 ↔ _
  simp only [j, pairs, List.zip_cons_cons, List.findIdx_cons, List.length_cons, Option.some.injEq]
  cases right <;> split <;> simp_all <;> split <;> omega

/-- Three left endpoints coincide at the first pair. Shorter inputs
    have no pair and all twelve contracts return the length. -/
theorem one_question_lower_bound (xs : List Int) (key : Int) :
    ∃ n : Int, 3 ≤ adjacentModes.countP (fun op => op.answer xs key == some n) := by
  match xs with
  | [] => exact ⟨0, by change 3 ≤ 12; decide⟩
  | [x] => exact ⟨1, by change 3 ≤ 12; decide⟩
  | x :: y :: xs =>
    refine ⟨0, ?_⟩
    simp [adjacentModes, pairModes, List.countP_cons, leftZero, accepts]
    grind

-- For each possible intent, answer the selector's first question, then
-- ask it again on the surviving contracts. A singleton needs no follow-up.
#guard adjacentQuestion adjacentModes == [0,0,0,1,2,1]
#guard adjacentModes.length == 12 && adjacentModes.all fun target =>
  let xs := adjacentQuestion adjacentModes
  let options := adjacentModes.filter fun op => op.answer xs 0 == target.answer xs 0
  let ys := adjacentQuestion options
  options.length ≤ 3 && (options.filter fun op => op.answer ys 0 == target.answer ys 0).length == 1

end Theseus.Terminal.Query.Adjacent
