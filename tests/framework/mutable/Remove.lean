import Theseus.Framework.MutableInfer
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Transfer.Remove
cpp_mutable program "_Z9remove_ifPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => ∃ w : Nat, v = .num w ∧ w ≤ xs.length ∧
    a.take w = xs.filter (fun x => decide (x ≠ k)) ∧
    Each a (fun j x => w ≤ j → x = cell xs j))
  invariant (fun xs k a i w =>
    w ≤ i ∧ i ≤ xs.length ∧
    a.take w = (xs.take i).filter (fun x => decide (x ≠ k)) ∧
    Each a (fun j x => w ≤ j → x = cell xs j))
  decreases (fun xs _ _ i _ => xs.length - i)
#print axioms correct
end Demo.Transfer.Remove
