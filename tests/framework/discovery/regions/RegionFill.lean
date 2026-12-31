import Theseus.Framework.RegionDiscover
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Transfer.Infer.Fill
cpp_discover_regions program "_Z10fill_countPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => v = .num (min xs.length k.toNat) ∧
    Each a (fun j x => x = j))
#print axioms correct
end Demo.Transfer.Infer.Fill
