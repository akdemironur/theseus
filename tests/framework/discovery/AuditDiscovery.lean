import Exploration
import Strength
import Cut
import Observe
import Signed
import DiscoveryAudit

/-! The declarations below independently specify the argument order, domains,
    prices, write sets and answers expected of the development providers. -/
namespace AuditDiscovery
open Theseus Framework Framework.Buffer Framework.Buffer.Mutable
set_option maxRecDepth 8192

private def two {p} (d : Definition p) : Scalar.Layout Int :=
  Scalar.layoutOf d fun a n _ => [.ptr a, .int n]
private def three {p} (d : Definition p) : Scalar.Layout Int :=
  Scalar.layoutOf d fun a n k => [.ptr a, .int n, .int k]
private def fits (xs : List Int) (_ : Int) := xs.length ≤ 2147483647
private def whole (post : Mutable.Post) : Mutable.Post := fun xs k a v =>
  outside allCells xs k a ∧ post xs k a v
private def frozen (post : Mutable.Post) : Mutable.Post := fun xs k a v =>
  outside (fun _ _ _ => False) xs k a ∧ post xs k a v

example : Mutable.Contract Examples.program "_Z9close_gapPii" (two Examples.Gap.selected)
    fits 4 (whole fun xs _ a v => a = xs ∧ v = .num 0) := Examples.Gap.correct
example : Mutable.Contract Examples.program "_Z8classifyPiii" (three Examples.Classify.selected)
    fits 6 (whole fun xs _ a v => a = xs ∧ v = .num xs.length) := Examples.Classify.correct
example : Mutable.Contract Examples.program "_Z14mark_backwardsPii" (two Examples.Back.selected)
    fits 3 (whole fun _ _ a v => v = .unit ∧ Each a (fun i x => x = i)) := Examples.Back.correct
example : Mutable.Contract Examples.program "_Z9countdownPii" (two Examples.Reload.selected)
    fits 4 (whole fun xs _ a v => a = xs ∧ v = .num 0) := Examples.Reload.correct
example : Mutable.Contract Examples.program "_Z6stridePii" (two Examples.Overshoot.selected)
    (fun xs _ => xs.length ≤ 2147483645) 3 (whole fun xs _ a v => a = xs ∧
      ∃ i : Nat, v = .num i ∧ xs.length ≤ i ∧ i ≤ xs.length + 2) := Examples.Overshoot.correct
example : Mutable.Contract Examples.program "_Z5weighPii" (two Examples.Weight.selected)
    (fun xs _ => xs.length ≤ 1073741823) 4 (whole fun xs _ a v => a = xs ∧
      ∃ t : Nat, v = .num t ∧ xs.length ≤ t ∧ t ≤ 2 * xs.length) := Examples.Weight.correct

example : Mutable.Contract Strength.program "_Z6expandPii" (two Strength.Affine.selected)
    (fun xs _ => xs.length ≤ 715827882) 4
    (whole fun xs _ a v => a = xs ∧ v = .num (3 * xs.length)) := Strength.Affine.correct
example : Mutable.Contract Strength.program "_Z12shift_valuesPii" (two Strength.Content.selected)
    (fun xs _ => xs.length ≤ 2147483647 ∧ Elements xs (fun x => -2147483648 ≤ x ∧ x < 2147483647))
    3 (whole fun xs _ a v => v = .unit ∧ ∀ j, j < a.length → cell a j = cell xs j + 1) :=
  Strength.Content.correct
example : Mutable.Contract Strength.program "_Z6mirrorPii" (two Strength.TwoEnds.selected)
    fits 5 (whole fun xs _ a v => v = .unit ∧ a.Perm xs ∧
      Each a (fun j x => x = cell xs (xs.length - 1 - j))) := Strength.TwoEnds.correct

example : Mutable.Contract Demo.program "_Z11lower_boundPKiii" (three IndependentCut.selected)
    (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·)) 6
    (frozen fun xs k a v => a = xs ∧ v = .num (xs.findIdx (fun x => decide (k ≤ x)))) :=
  IndependentCut.correct
example : Mutable.Contract Demo.program "_Z11count_equalPKiii" (three IndependentCount.selected)
    fits 5 (frozen fun xs k a v => a = xs ∧ v = .num (xs.count k)) := IndependentCount.correct

example : Mutable.Contract Signed.program "_Z7descendPii" (two Signed.Down.selected)
    fits 3 (whole fun _ _ a v => v = .unit ∧ Each a (fun i x => x = i)) := Signed.Down.correct
example : Mutable.Contract Signed.program "_Z4bandPii" (two Signed.Band.selected)
    fits 4 (frozen fun xs _ a v => a = xs ∧ v = .num xs.length) := Signed.Band.correct

open Lean DiscoveryAudit
private def providers : List Provider := [
  ⟨`Examples.Gap, `Exploration, `Development, ``Examples.program, "_Z9close_gapPii", 2, 4, 0,
   false, true, "!=", [``Runs.branch, ``Read.atIndex, ``Runs.increase, ``Runs.decrease],
   [``Read.binary, ``Read.localVar], []⟩,
  ⟨`Examples.Classify, `Exploration, `Development, ``Examples.program, "_Z8classifyPiii", 3, 6, 0,
   false, true, ">", [``Runs.branch, ``Read.atIndex, ``Runs.increase, ``Runs.decrease],
   [``Read.binary, ``Read.localVar], []⟩,
  ⟨`Examples.Back, `Exploration, `Development, ``Examples.program, "_Z14mark_backwardsPii", 1, 3, 1,
   false, false, "!=", [``Runs.decrease], [], [``Examples.Back.point0]⟩,
  ⟨`Examples.Reload, `Exploration, `Development, ``Examples.program, "_Z9countdownPii", 2, 4, 0,
   true, true, ">", [``Runs.branch, ``Runs.decrease, ``Runs.localWrite], [``Read.localVar], []⟩,
  ⟨`Examples.Overshoot, `Exploration, `Development, ``Examples.program, "_Z6stridePii", 1, 3, 0,
   false, true, "<", [``Runs.localWrite, ``Read.binary], [``Read.localVar], []⟩,
  ⟨`Examples.Weight, `Exploration, `Development, ``Examples.program, "_Z5weighPii", 2, 4, 0,
   false, true, "<", [``Runs.branch, ``Read.atIndex, ``Runs.localWrite, ``Runs.increase],
   [``Read.localVar], []⟩,
  ⟨`Strength.Affine, `Strength, `StrengthProgram, ``Strength.program, "_Z6expandPii", 2, 4, 0,
   false, true, "<", [``Runs.localWrite, ``Runs.increase, ``Read.binary], [``Read.localVar], []⟩,
  ⟨`Strength.Content, `Strength, `StrengthProgram, ``Strength.program, "_Z12shift_valuesPii", 1, 3, 1,
   false, false, "<", [``Runs.increase, ``Read.atIndex], [], [``Strength.Content.point0, ``Elements.atIndex]⟩,
  ⟨`Strength.TwoEnds, `Strength, `StrengthProgram, ``Strength.program, "_Z6mirrorPii", 3, 5, 2,
   false, false, "<", [``Runs.decrease, ``Runs.localWrite, ``Runs.increase, ``Read.atIndex, ``Mutable.exchange],
   [], [``Strength.TwoEnds.point0, ``Mutable.perm_exchange]⟩,
  ⟨`IndependentCut, `Cut, `Program, ``Demo.program, "_Z11lower_boundPKiii", 3, 6, 0,
   false, true, "<", [``Runs.branch, ``Read.atIndex, ``Runs.localWrite, ``Discovery.diffQuotient,
     ``Discovery.cutAlign], [``Read.localVar], [``IndependentCut.observation, ``Scalar.partitionAt,
     ``List.findIdx_le_length]⟩,
  ⟨`IndependentCount, `Observe, `Program, ``Demo.program, "_Z11count_equalPKiii", 2, 5, 0,
   false, true, "<", [``Runs.branch, ``Read.atIndex, ``Runs.increase, ``List.count_append,
     ``Mutable.take_succ_cell], [``Read.localVar], []⟩,
  ⟨`Signed.Down, `Signed, `Coordinates, ``Signed.program, "_Z7descendPii", 1, 3, 1,
   false, false, ">=", [``Runs.decrease, ``Discovery.nonnegative], [], [``Signed.Down.point0]⟩,
  ⟨`Signed.Band, `Signed, `Coordinates, ``Signed.program, "_Z4bandPii", 2, 4, 0,
   false, true, "<", [``Runs.branch, ``Read.atIndex, ``Runs.increase, ``Runs.decrease],
   [``Read.localVar, ``Read.binary], []⟩]

/-- After the successful run, require each incorrect expectation to fail
    specifically at the corresponding structural check. -/
private def reject (r : Provider) (part : String) : CoreM Unit := do
  try
    checkProvider (← getEnv) r
  catch e =>
    let msg ← e.toMessageData.toString
    if msg.contains part then
      logInfo s!"rejected {msg}"
      return
    throw e
  throwError "{r.ns} accepted wrong expectation for {part}"

set_option maxHeartbeats 16000000 in
run_meta do
  checkProviders providers
  let gap :: _ :: back :: reload :: _ := providers | throwError "missing control cases"
  reject {gap with pairRank := true} "wrong natural or paired rank"
  reject {reload with pairRank := false} "wrong natural or paired rank"
  reject {gap with key := reload.key} "wrong definition query"
  reject {gap with guardOp := "=="} "expected source guard"
  reject {gap with slots := 3} "changed target, layout, precondition or cost"
  reject {gap with integer := false} "expected live Theseus.Framework.Buffer.Mutable.Runs.returnVoid"
  reject {gap with step := [``Runs.localWrite]} "missing Theseus.Framework.Buffer.Runs.localWrite in loop body"
  reject {back with writes := 0} "expected 0 checked writes, found 1"

end AuditDiscovery
