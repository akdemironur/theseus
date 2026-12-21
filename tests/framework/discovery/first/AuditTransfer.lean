import DiscoveryAudit
import Positive1
import Positive2
import Positive3
import Positive4
import Positive5
import Positive6
import Positive7

open Lean Theseus Framework Framework.Buffer Framework.Buffer.Mutable

example : Mutable.Contract Demo.Transfer.program "_Z13pair_capacityiPKi"
    (Scalar.layoutOf Demo.Transfer.Positive1.selected fun a n _ => [.int n, .ptr a])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧
      v = .num (xs.length / 2 : Nat) ∧ a = xs) := Demo.Transfer.Positive1.correct

example : Mutable.Contract Demo.Transfer.program "_Z11number_rowsPii"
    (Scalar.layoutOf Demo.Transfer.Positive2.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 3
    (fun xs k a v => outside allCells xs k a ∧
      v = .unit ∧ Each a (fun j x => x = (j : Int) + 1)) := Demo.Transfer.Positive2.correct

example : Mutable.Contract Demo.Transfer.program "_Z15first_differentiPKii"
    (Scalar.layoutOf Demo.Transfer.Positive3.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ a = xs ∧ ∃ r : Nat, v = .num r ∧
      r ≤ xs.length ∧ Each a (fun j x => (j < r → x = k) ∧ (j = r → x ≠ k))) :=
  Demo.Transfer.Positive3.correct

example : Mutable.Contract Demo.Transfer.program "_Z7reflectPii"
    (Scalar.layoutOf Demo.Transfer.Positive4.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ Each a (fun j x =>
      (j + j < xs.length → x = cell xs j) ∧
      (xs.length ≤ j + j → x = cell xs (xs.length - 1 - j)))) := Demo.Transfer.Positive4.correct

example : Mutable.Contract Demo.Transfer.program "_Z6redactiPii"
    (Scalar.layoutOf Demo.Transfer.Positive5.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 5
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ Each a (fun j x =>
      (cell xs j = k → x = 0) ∧ (cell xs j ≠ k → x = cell xs j))) := Demo.Transfer.Positive5.correct

example : Mutable.Contract Demo.Transfer.program "_Z11vote_marginPKiii"
    (Scalar.layoutOf Demo.Transfer.Positive6.selected fun a n k => [.ptr a, .int n, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 6
    (fun xs k a v => outside allCells xs k a ∧ a = xs ∧
      v = .num (2 * (xs.count k : Int) - (xs.length : Int))) := Demo.Transfer.Positive6.correct

example : Mutable.Contract Demo.Transfer.program "_Z8classifyiPii"
    (Scalar.layoutOf Demo.Transfer.Positive7.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ Each a (fun j x =>
      (cell xs j < k → x = 0) ∧ (k ≤ cell xs j → x = 1))) := Demo.Transfer.Positive7.correct

set_option maxHeartbeats 12000000 in
run_meta DiscoveryAudit.checkProviders [
  ⟨`Demo.Transfer.Positive1, `Positive1, `Unseen, ``Demo.Transfer.program,
    "_Z13pair_capacityiPKi", 2, 4, 0, false, true, "<",
    [``Runs.localWrite, ``Read.binary, ``Runs.increase], [``Read.localVar], []⟩,
  ⟨`Demo.Transfer.Positive2, `Positive2, `Unseen, ``Demo.Transfer.program,
    "_Z11number_rowsPii", 1, 3, 1, false, false, "<", [``Runs.decrease], [], []⟩,
  ⟨`Demo.Transfer.Positive3, `Positive3, `Unseen, ``Demo.Transfer.program,
    "_Z15first_differentiPKii", 2, 5, 0, false, true, "<",
    [``Runs.branch, ``Read.atIndex, ``Runs.increase, ``Runs.localWrite], [``Read.localVar], [``Demo.Transfer.Positive3.atResult0]⟩,
  ⟨`Demo.Transfer.Positive4, `Positive4, `Unseen, ``Demo.Transfer.program,
    "_Z7reflectPii", 2, 4, 1, false, false, "<", [``Runs.decrease, ``Runs.increase, ``Read.atIndex], [], []⟩,
  ⟨`Demo.Transfer.Positive5, `Positive5, `Unseen, ``Demo.Transfer.program,
    "_Z6redactiPii", 2, 5, 1, true, false, "<",
    [``Runs.branch, ``Read.atIndex, ``Runs.decrease, ``Runs.increase], [], []⟩,
  ⟨`Demo.Transfer.Positive6, `Positive6, `Unseen, ``Demo.Transfer.program,
    "_Z11vote_marginPKiii", 3, 6, 0, false, true, "<",
    [``Runs.branch, ``Read.atIndex, ``Runs.increase], [``Read.localVar, ``Read.binary], [``List.count_append, ``List.length_append]⟩,
  ⟨`Demo.Transfer.Positive7, `Positive7, `Unseen, ``Demo.Transfer.program,
    "_Z8classifyiPii", 1, 4, 2, false, false, "<", [``Runs.branch, ``Runs.increase, ``Read.atIndex], [], []⟩]
