import Theseus.Framework.RegionDiscover
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Witnessed.Fill
cpp_discover_regions Demo.Transfer.program "_Z10fill_countPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => Each a (fun j x => x = j) ∧
    ∃ t : Nat, Value.num t = v ∧ t ≤ xs.length ∧ min xs.length k.toNat = t)
#print axioms correct
end Witnessed.Fill
