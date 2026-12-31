import Theseus.Framework.ScalarExtrema
import Theseus.Terminal.QueryExamples

/-! A record compares a reading with all earlier readings and the
    initial record. Equal values matter in the inclusive variants. -/
namespace Theseus.Terminal.Query.Records

open Theseus.Framework.Buffer.Scalar

private def combine (m : RecordMode) : Int → Int → Int :=
  match m.kind with
  | .minimum => min
  | .maximum => max

private def hit (m : RecordMode) (x best : Int) : Bool :=
  match m.kind, m.ties with
  | .minimum, false => x < best
  | .minimum, true => x ≤ best
  | .maximum, false => x > best
  | .maximum, true => x ≥ best

theorem record_answer (m : RecordMode) (xs : List Int) (key : Int) :
    (Operation.records m).answer xs key = some (recordCount xs key (combine m) (hit m) : Int) := by
  obtain ⟨kind, ties⟩ := m
  cases kind <;> cases ties <;> rfl

theorem record_question_separates :
    let answers := recordModes.map fun op => op.answer recordProbe.1 recordProbe.2
    recordProbe.1.length = 3 ∧ answers.Nodup ∧
      answers = [some 1, some 0, some 3, some 2] := by decide

theorem record_question_minimal (xs : List Int) (key : Int)
    (separates : (recordModes.map fun op => op.answer xs key).Nodup) :
    3 ≤ xs.length := by
  let counts := (List.range (xs.length + 1)).map fun i => some (Int.ofNat i)
  have valid (m : RecordMode) : (Operation.records m).answer xs key ∈ counts := by
    rw [record_answer]
    exact List.mem_map.mpr ⟨_, List.mem_range.mpr (Nat.lt_succ_of_le (recordBound _ _ _ _)), rfl⟩
  have subset : (recordModes.map fun op => op.answer xs key) ⊆ counts := by
    intro y hy
    obtain ⟨op, member, rfl⟩ := List.mem_map.mp hy
    simp [recordModes] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact valid _
  have bound := separates.length_le_of_subset subset
  simp [recordModes, counts] at bound
  omega

-- Fixed threshold, predecessor, running high and running high with ties.
#guard ([.named .gt, .transition .gt, .records ⟨.maximum,false⟩,
  .records ⟨.maximum,true⟩] : List Operation).map (·.answer [4,1,2,4] 0) ==
    [some 4, some 3, some 1, some 2]

end Theseus.Terminal.Query.Records
