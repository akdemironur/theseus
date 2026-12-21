import DiscoveryAudit
import FinalPositive1
import FinalPositive3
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

set_option maxHeartbeats 8000000 in
run_meta DiscoveryAudit.checkProviders [
  ⟨`Demo.Transfer.Positive1, `FinalPositive1, `Third, ``Demo.Transfer.program,
    "_Z15distance_to_endiPi", 2, 4, 1, false, false, ">",
    [``Runs.increase, ``Runs.decrease], [], [``Demo.Transfer.Positive1.point0]⟩,
  ⟨`Demo.Transfer.Positive3, `FinalPositive3, `Third, ``Demo.Transfer.program,
    "_Z16set_left_channelPiii", 1, 4, 1, false, false, "<",
    [``Runs.localWrite, ``Read.binary], [], [``Demo.Transfer.Positive3.point0]⟩,
  ⟨`Demo.Transfer.Positive6, `FinalPositive6, `Third, ``Demo.Transfer.program,
    "_Z9step_maskiiPi", 2, 5, 2, false, false, "<",
    [``Runs.branch, ``Runs.increase, ``Runs.decrease], [], [``Demo.Transfer.Positive6.point0]⟩]
