import Theseus.Framework.MutableInfer
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Transfer.Fill
cpp_mutable program "_Z10fill_countPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => v = .num (min xs.length k.toNat) ∧
    Each a (fun j x => x = j))
  invariant (fun xs k a i hits =>
    i ≤ xs.length ∧ hits = min i k.toNat ∧ Each a (fun j x => j < i → x = j))
  decreases (fun xs _ _ i _ => xs.length - i)
#print axioms correct
end Demo.Transfer.Fill
