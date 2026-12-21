import DiscoveryAudit
import TrialPositive1
import TrialPositive2
import TrialPositive3
import TrialPositive4
import TrialPositive5
import TrialPositive6
import TrialPositive7
import TrialPositive8

open Lean Theseus Framework Framework.Buffer Framework.Buffer.Mutable

example : Mutable.Contract Demo.Transfer.program "_Z8fill_alliPii"
    (Scalar.layoutOf Demo.Transfer.Positive1.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧
      v = .unit ∧ Each a (fun _ x => x = k)) := Demo.Transfer.Positive1.correct

example : Mutable.Contract Demo.Transfer.program "_Z5delayPii"
    (Scalar.layoutOf Demo.Transfer.Positive2.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 3
    (fun xs k a v => outside allCells xs k a ∧
      v = .unit ∧ Each a (fun j x => x = cell xs (j - 1))) := Demo.Transfer.Positive2.correct

example : Mutable.Contract Demo.Transfer.program "_Z16rounded_capacityPKii"
    (Scalar.layoutOf Demo.Transfer.Positive3.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483646) 3
    (fun xs k a v => outside allCells xs k a ∧
      v = .num ((xs.length + 2) / 3 * 3 : Nat) ∧ a = xs) := Demo.Transfer.Positive3.correct

example : Mutable.Contract Demo.Transfer.program "_Z11count_belowiPKii"
    (Scalar.layoutOf Demo.Transfer.Positive4.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 6
    (fun xs k a v => outside allCells xs k a ∧ a = xs ∧
      v = .num (xs.countP (fun x => decide (x < k)))) := Demo.Transfer.Positive4.correct

example : Mutable.Contract Demo.Transfer.program "_Z11rotate_leftPii"
    (Scalar.layoutOf Demo.Transfer.Positive5.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ Each a (fun j x =>
      (j + 1 < xs.length → x = cell xs (j + 1)) ∧ (j + 1 = xs.length → x = cell xs 0))) :=
  Demo.Transfer.Positive5.correct

example : Mutable.Contract Demo.Transfer.program "_Z7rectifyPii"
    (Scalar.layoutOf Demo.Transfer.Positive6.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 3
    (fun xs k a v => outside allCells xs k a ∧
      v = .unit ∧ Each a (fun j x => x = max 0 (cell xs j))) := Demo.Transfer.Positive6.correct

example : Mutable.Contract Demo.Transfer.program "_Z7uniformiiPKi"
    (Scalar.layoutOf Demo.Transfer.Positive7.selected fun a n k => [.int n, .int k, .ptr a])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ a = xs ∧
      v = .num (if xs.all (fun x => x == k) then 1 else 0)) := Demo.Transfer.Positive7.correct

example : Mutable.Contract Demo.Transfer.program "_Z15order_neighborsPii"
    (Scalar.layoutOf Demo.Transfer.Positive8.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ a.Perm xs ∧
      Each a (fun j x => j % 2 = 0 → j + 1 < xs.length → x ≤ cell a (j + 1))) :=
  Demo.Transfer.Positive8.correct

set_option maxHeartbeats 12000000 in
run_meta DiscoveryAudit.checkProviders [
  ⟨`Demo.Transfer.Positive1, `TrialPositive1, `Second, ``Demo.Transfer.program,
    "_Z8fill_alliPii", 1, 4, 1, false, false, "!=",
    [``Runs.increase, ``Read.localVar], [], [``Demo.Transfer.Positive1.point0]⟩,
  ⟨`Demo.Transfer.Positive2, `TrialPositive2, `Second, ``Demo.Transfer.program,
    "_Z5delayPii", 1, 3, 1, false, false, ">",
    [``Runs.decrease, ``Read.atIndex, ``Read.binary], [], [``Demo.Transfer.Positive2.point0]⟩,
  ⟨`Demo.Transfer.Positive3, `TrialPositive3, `Second, ``Demo.Transfer.program,
    "_Z16rounded_capacityPKii", 1, 3, 0, false, true, "<",
    [``Runs.localWrite, ``Read.binary], [``Read.localVar], []⟩,
  ⟨`Demo.Transfer.Positive4, `TrialPositive4, `Second, ``Demo.Transfer.program,
    "_Z11count_belowiPKii", 3, 6, 0, false, true, "<",
    [``Runs.branch, ``Read.atIndex, ``Runs.increase, ``Runs.decrease], [``Read.localVar],
    [``List.countP_append, ``Mutable.take_succ_cell]⟩,
  ⟨`Demo.Transfer.Positive5, `TrialPositive5, `Second, ``Demo.Transfer.program,
    "_Z11rotate_leftPii", 3, 5, 2, false, false, "<",
    [``Runs.branch, ``Read.atIndex, ``Runs.localWrite, ``Runs.decrease, ``Runs.increase],
    [], [``Demo.Transfer.Positive5.point0]⟩,
  ⟨`Demo.Transfer.Positive6, `TrialPositive6, `Second, ``Demo.Transfer.program,
    "_Z7rectifyPii", 1, 3, 1, false, false, "!=",
    [``Runs.decrease, ``Runs.branch, ``Read.atIndex], [], [``Demo.Transfer.Positive6.point0]⟩,
  ⟨`Demo.Transfer.Positive7, `TrialPositive7, `Second, ``Demo.Transfer.program,
    "_Z7uniformiiPKi", 2, 5, 0, false, true, ">",
    [``Runs.decrease, ``Runs.branch, ``Read.atIndex, ``Runs.localWrite], [``Read.localVar],
    [``Discovery.dropPrevious]⟩,
  ⟨`Demo.Transfer.Positive8, `TrialPositive8, `Second, ``Demo.Transfer.program,
    "_Z15order_neighborsPii", 2, 4, 2, false, false, "<",
    [``Runs.branch, ``Read.atIndex, ``Runs.localWrite, ``Mutable.exchange],
    [], [``Mutable.perm_exchange]⟩]
