import Theseus.Framework.RegionDiscover
import TransferProgram

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Transfer.Infer.Reverse
cpp_discover_regions program "_Z7reversePii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs _ a v => v = .unit ∧ a = xs.reverse)
#print axioms correct
end Demo.Transfer.Infer.Reverse
