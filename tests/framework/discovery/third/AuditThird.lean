import DiscoveryAudit
import FinalPositive1
import FinalPositive2
import FinalPositive3
import FinalPositive4
import FinalPositive5
import FinalPositive6

open Lean Theseus Framework Framework.Buffer Framework.Buffer.Mutable

example : Mutable.Contract Demo.Transfer.program "_Z15distance_to_endiPi"
    (Scalar.layoutOf Demo.Transfer.Positive1.selected fun a n _ => [.int n, .ptr a])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧
      v = .unit ∧ Each a (fun j x => x = (xs.length - 1 - j : Nat))) :=
  Demo.Transfer.Positive1.correct

example : Mutable.Contract Demo.Transfer.program "_Z16set_left_channelPiii"
    (Scalar.layoutOf Demo.Transfer.Positive3.selected fun a n k => [.ptr a, .int n, .int k])
    (fun xs _ => xs.length ≤ 2147483646) 4
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ Each a (fun j x =>
      (j % 2 = 0 → x = k) ∧ (j % 2 = 1 → x = cell xs j))) := Demo.Transfer.Positive3.correct

example : Mutable.Contract Demo.Transfer.program "_Z9step_maskiiPi"
    (Scalar.layoutOf Demo.Transfer.Positive6.selected fun a n k => [.int n, .int k, .ptr a])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ Each a (fun j x =>
      ((j : Int) < k → x = 0) ∧ (k ≤ (j : Int) → x = 1))) := Demo.Transfer.Positive6.correct

example : Mutable.Contract Demo.Transfer.program "_Z10since_lastPKiii"
    (Scalar.layoutOf Demo.Transfer.Positive2.selected fun a n k => [.ptr a, .int n, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ a = xs ∧
      v = .num (xs.reverse.findIdx (fun x => x == k))) := Demo.Transfer.Positive2.correct

example : Mutable.Contract Demo.Transfer.program "_Z19broadcast_frequencyiPii"
    (Scalar.layoutOf Demo.Transfer.Positive4.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 6
    (fun xs k a v => outside allCells xs k a ∧ v = .num (xs.count k) ∧
      Each a (fun _ x => x = (xs.count k : Int))) := Demo.Transfer.Positive4.correct

example : Mutable.Contract Demo.Transfer.program "_Z12running_peakPii"
    (Scalar.layoutOf Demo.Transfer.Positive5.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧
      Each a (fun j x => x = (xs.take (j + 1)).foldl max 0)) := Demo.Transfer.Positive5.correct

set_option maxHeartbeats 12000000 in
run_meta DiscoveryAudit.checkProviders [
  ⟨`Demo.Transfer.Positive1, `FinalPositive1, `Third, ``Demo.Transfer.program,
    "_Z15distance_to_endiPi", 2, 4, 1, false, false, ">",
    [``Runs.increase, ``Runs.decrease], [], [``Demo.Transfer.Positive1.point0]⟩,
  ⟨`Demo.Transfer.Positive3, `FinalPositive3, `Third, ``Demo.Transfer.program,
    "_Z16set_left_channelPiii", 1, 4, 1, false, false, "<",
    [``Runs.localWrite, ``Read.binary], [], [``Demo.Transfer.Positive3.point0]⟩,
  ⟨`Demo.Transfer.Positive2, `FinalPositive2, `Third, ``Demo.Transfer.program,
    "_Z10since_lastPKiii", 2, 5, 0, false, true, "<",
    [``Runs.branch, ``Read.atIndex, ``Runs.localWrite, ``Runs.increase], [``Read.localVar],
    [``List.reverse_append, ``List.findIdx_cons]⟩,
  ⟨`Demo.Transfer.Positive4, `FinalPositive4, `Third, ``Demo.Transfer.program,
    "_Z19broadcast_frequencyiPii", 3, 6, 1, false, true, "<",
    [``Runs.branch, ``Runs.increase, ``Runs.decrease, ``Read.atIndex], [``Read.localVar],
    [``Demo.Transfer.Positive4.reduction0, ``Demo.Transfer.Positive4.point0, ``Discovery.dropPrevious]⟩,
  ⟨`Demo.Transfer.Positive5, `FinalPositive5, `Third, ``Demo.Transfer.program,
    "_Z12running_peakPii", 2, 4, 1, false, false, "!=",
    [``Runs.branch, ``Runs.increase, ``Read.atIndex, ``Runs.localWrite], [],
    [``Demo.Transfer.Positive5.boundary0, ``Demo.Transfer.Positive5.point0, ``List.foldl_append]⟩,
  ⟨`Demo.Transfer.Positive6, `FinalPositive6, `Third, ``Demo.Transfer.program,
    "_Z9step_maskiiPi", 2, 5, 2, false, false, "<",
    [``Runs.branch, ``Runs.increase, ``Runs.decrease], [], [``Demo.Transfer.Positive6.point0]⟩]
