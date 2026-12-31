import Theseus.Framework.RegionDiscover
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Mixed.Fill
cpp_discover_regions Demo.Transfer.program "_Z10fill_countPiii"
  requires (fun xs _ => 0 < xs.length ∧ xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => 0 < a.length ∧ v = .num (min xs.length k.toNat) ∧
    Each a (fun j x => x = j))
#print axioms correct
end Mixed.Fill
