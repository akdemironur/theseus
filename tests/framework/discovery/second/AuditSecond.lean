import DiscoveryAudit
import TrialPositive1
import TrialPositive4

open Lean Theseus Framework Framework.Buffer Framework.Buffer.Mutable

example : Mutable.Contract Demo.Transfer.program "_Z8fill_alliPii"
    (Scalar.layoutOf Demo.Transfer.Positive1.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 4
    (fun xs k a v => outside allCells xs k a ∧
      v = .unit ∧ Each a (fun _ x => x = k)) := Demo.Transfer.Positive1.correct

example : Mutable.Contract Demo.Transfer.program "_Z11count_belowiPKii"
    (Scalar.layoutOf Demo.Transfer.Positive4.selected fun a n k => [.int n, .ptr a, .int k])
    (fun xs _ => xs.length ≤ 2147483647) 6
    (fun xs k a v => outside allCells xs k a ∧ a = xs ∧
      v = .num (xs.countP (fun x => decide (x < k)))) := Demo.Transfer.Positive4.correct

set_option maxHeartbeats 8000000 in
run_meta DiscoveryAudit.checkProviders [
  ⟨`Demo.Transfer.Positive1, `TrialPositive1, `Second, ``Demo.Transfer.program,
    "_Z8fill_alliPii", 1, 4, 1, false, false, "!=",
    [``Runs.increase, ``Read.localVar], [], [``Demo.Transfer.Positive1.point0]⟩,
  ⟨`Demo.Transfer.Positive4, `TrialPositive4, `Second, ``Demo.Transfer.program,
    "_Z11count_belowiPKii", 3, 6, 0, false, true, "<",
    [``Runs.branch, ``Read.atIndex, ``Runs.increase, ``Runs.decrease], [``Read.localVar],
    [``List.countP_append, ``Mutable.take_succ_cell]⟩]
