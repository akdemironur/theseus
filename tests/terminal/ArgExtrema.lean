import Theseus.Framework.ScalarExtrema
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

end Theseus.Terminal.Query.ArgExtrema
