import Theseus.Framework.RegionDiscover
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Transfer.Infer.Remove
cpp_discover_regions program "_Z9remove_ifPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => ∃ w : Nat, v = .num w ∧ w ≤ xs.length ∧
    a.take w = xs.filter (fun x => decide (x ≠ k)) ∧
    Each a (fun j x => w ≤ j → x = cell xs j))
#print axioms correct
end Demo.Transfer.Infer.Remove
