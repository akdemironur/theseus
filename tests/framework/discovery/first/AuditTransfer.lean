import DiscoveryAudit
import Positive2
import Positive4
import Positive7

open Lean Theseus Framework Framework.Buffer Framework.Buffer.Mutable

example : Mutable.Contract Demo.Transfer.program "_Z11number_rowsPii"
    (Scalar.layoutOf Demo.Transfer.Positive2.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 3
    (fun xs k a v => outside allCells xs k a ∧
      v = .unit ∧ Each a (fun j x => x = (j : Int) + 1)) := Demo.Transfer.Positive2.correct

example : Mutable.Contract Demo.Transfer.program "_Z7reflectPii"
    (Scalar.layoutOf Demo.Transfer.Positive4.selected fun a n _ => [.ptr a, .int n])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ Each a (fun j x =>
      (j + j < xs.length → x = cell xs j) ∧
      (xs.length ≤ j + j → x = cell xs (xs.length - 1 - j)))) := Demo.Transfer.Positive4.correct

example : Mutable.Contract Demo.Transfer.program "_Z8classifyiPii"
    (Scalar.layoutOf Demo.Transfer.Positive7.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧ v = .unit ∧ Each a (fun j x =>
      (cell xs j < k → x = 0) ∧ (k ≤ cell xs j → x = 1))) := Demo.Transfer.Positive7.correct

set_option maxHeartbeats 8000000 in
run_meta DiscoveryAudit.checkProviders [
  ⟨`Demo.Transfer.Positive2, `Positive2, `Unseen, ``Demo.Transfer.program,
    "_Z11number_rowsPii", 1, 3, 1, false, false, "<", [``Runs.decrease], [], []⟩,
  ⟨`Demo.Transfer.Positive4, `Positive4, `Unseen, ``Demo.Transfer.program,
    "_Z7reflectPii", 2, 4, 1, false, false, "<", [``Runs.decrease, ``Runs.increase, ``Read.atIndex], [], []⟩,
  ⟨`Demo.Transfer.Positive7, `Positive7, `Unseen, ``Demo.Transfer.program,
    "_Z8classifyiPii", 1, 4, 2, false, false, "<", [``Runs.branch, ``Runs.increase, ``Read.atIndex], [], []⟩]
