import Theseus.Framework.ScalarWindow
import Theseus.Terminal.QueryExamples

/-! A single slice distinguishes both the extremum and the tie rule. -/
namespace Theseus.Terminal.Query.ArgExtrema

open Theseus.Framework.Buffer.Scalar

def comparison (mode : ArgExtremum) (candidate best : Int) : Bool :=
  match mode.kind, mode.last with
  | .minimum, false => decide (candidate < best)
  | .minimum, true => decide (candidate ≤ best)
  | .maximum, false => decide (candidate > best)
  | .maximum, true => decide (candidate ≥ best)

-- Pin both the order of operands and the treatment of equal values.
#guard argExtrema.map Operation.name == ["argmin-first", "argmin-last", "argmax-first", "argmax-last"]
#guard argExtrema.map Operation.objective == (["<","≤",">","≥"].map fun op =>
  s!"(xs.zipIdx.foldl (fun best entry => if decide (entry.1 {op} best.1) then entry else best) (xs.headD 0, 0)).2")

theorem arg_answer (mode : ArgExtremum) (xs : List Int) (key : Int) :
    (Operation.argExtremum mode).answer xs key = some (argIndex xs (comparison mode) : Int) := by
  obtain ⟨kind, last⟩ := mode
  cases kind <;> cases last <;> rfl

theorem arg_question_separates :
    let answers := argExtrema.map fun op => op.answer argProbe 0
    argProbe = [0,1,0,1] ∧ answers.Nodup ∧
      answers = [some 0, some 2, some 1, some 3] := by
  decide

/-- Every nonempty input has only as many possible answers as it has
    positions. On the empty input all four answers are zero. -/
theorem arg_question_minimal (xs : List Int) (key : Int)
    (separates : (argExtrema.map fun op => op.answer xs key).Nodup) :
    4 ≤ xs.length := by
  by_cases empty : xs = []
  · subst xs
    simp [argExtrema, arg_answer, argIndex] at separates
  have pos := List.length_pos_iff.mpr empty
  let positions := (List.range xs.length).map fun i => some (Int.ofNat i)
  have valid (mode : ArgExtremum) : (Operation.argExtremum mode).answer xs key ∈ positions := by
    rw [arg_answer]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (argIndexLt xs (comparison mode) pos), rfl⟩
  have subset : (argExtrema.map fun op => op.answer xs key) ⊆ positions := by
    intro y hy
    obtain ⟨op, member, rfl⟩ := List.mem_map.mp hy
    simp [argExtrema] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact valid _
  simpa [argExtrema, positions] using separates.length_le_of_subset subset

private def startAnswers (xs : List Int) (k : Nat) : List (Option Int) :=
  [windowStart xs k (windowBetter false false), windowStart xs k (windowBetter false true),
   windowStart xs k (windowBetter true false), windowStart xs k (windowBetter true true)].map
    fun i => some (Int.ofNat i)

theorem window_arg_answers (xs : List Int) (k : Nat) :
    startAnswers xs k = argExtrema.map fun op => op.answer (windowSums xs k) 0 := by
  rfl

/-- At width two the sums are [-1,-1,4,4]. Both extrema have two
    occurrences, and neither value can be mistaken for an index. -/
theorem window_question_separates :
    let xs := [0,-1,0,4,0]
    let width := 2
    let answers := startAnswers xs width ++
      [(Operation.window .minimum).answer xs width, (Operation.window .maximum).answer xs width]
    answers.Nodup ∧ answers = [some 0, some 1, some 2, some 3, some (-1), some 4] := by
  decide +kernel

/-- Four distinct index results require four full windows. -/
theorem window_question_minimal (xs : List Int) (k : Nat)
    (separates : (startAnswers xs k).Nodup) :
    k + 3 ≤ xs.length := by
  rw [window_arg_answers] at separates
  have enough := arg_question_minimal (windowSums xs k) 0 separates
  simp only [windowSums, List.length_map, List.length_range] at enough
  omega

#guard windowStart [1,2,1] 2 (windowBetter true false) == 0
#guard windowStart [1,2,1] 2 (windowBetter true true) == 1
#guard windowStart [1,2,1,4] 2 (windowBetter true true) == 2
#guard windowStart [1,2,1,4] 2 (windowBetter false false) == 0
#guard windowStart [1,2,1,4] 2 (windowBetter false true) == 1

#guard extrema.map Operation.name ==
  ["argmin-first", "argmin-last", "argmax-first", "argmax-last", "min-value", "max-value"]

theorem extremum_question_separates :
    let answers := extrema.map fun op => op.answer extremumProbe 0
    answers.Nodup ∧ answers = [some 0, some 2, some 1, some 3, some (-2), some 4] := by
  decide

theorem extremum_question_minimal (xs : List Int) (key : Int)
    (separates : (extrema.map fun op => op.answer xs key).Nodup) :
    4 ≤ xs.length := by
  rw [extrema, List.map_append] at separates
  exact arg_question_minimal xs key (List.nodup_append.mp separates).1

/-- The mathematical default for an empty fold cannot escape into the
    interview as an admitted result. The logical key is irrelevant. -/
example (kind : Extremum) (key : Int) : (Operation.unseeded kind).answer [] key = none := rfl

theorem unseeded_answer (kind : Extremum) (xs : List Int) (key : Int) (h : 0 < xs.length)
    (bound : xs.length ≤ 2147483647) (items : ∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) :
    (Operation.unseeded kind).answer xs key = some (kind.value xs (xs.headD 0)) := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have good : (x :: xs).all (fun y => -2147483648 ≤ y && y ≤ 2147483647) = true := by
      simpa only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] using items
    simp at bound
    simp [Operation.answer, Extremum.unseeded?, good, bound, guard]

end Theseus.Terminal.Query.ArgExtrema
