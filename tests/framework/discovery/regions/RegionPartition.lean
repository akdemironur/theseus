import Theseus.Framework.RegionDiscover
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Transfer.Infer.Partition
cpp_discover_regions program "_Z9partitionPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => ∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧ a.Perm xs ∧
    Each a (fun j x => (j < r → x < k) ∧ (r ≤ j → k ≤ x)))
#print axioms correct
end Demo.Transfer.Infer.Partition
