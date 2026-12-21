import Theseus.Framework.MutableInfer
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Transfer.Reverse
cpp_mutable program "_Z7reversePii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => v = .unit ∧ a = xs.reverse)
  invariant (fun xs _ a lo hi _ =>
    lo + hi = xs.length ∧ a.Perm xs ∧
    Each a (fun i v =>
      ((i < lo ∨ hi ≤ i) → v = cell xs (xs.length - 1 - i)) ∧
      (lo ≤ i → i < hi → v = cell xs i)))
  decreases (fun _ _ _ lo hi _ => hi - lo)
#print axioms correct
end Demo.Transfer.Reverse
