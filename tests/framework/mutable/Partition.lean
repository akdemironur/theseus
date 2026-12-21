import Theseus.Framework.MutableInfer
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Transfer.Partition
cpp_mutable program "_Z9partitionPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => ∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧ a.Perm xs ∧
    Each a (fun j x => (j < r → x < k) ∧ (r ≤ j → k ≤ x)))
  invariant (fun xs k a left i _ =>
    left ≤ i ∧ i ≤ xs.length ∧ a.Perm xs ∧
    Each a (fun j x => (j < left → x < k) ∧ (left ≤ j → j < i → k ≤ x)))
  decreases (fun xs _ _ _ i _ => xs.length - i)
#print axioms correct
end Demo.Transfer.Partition
