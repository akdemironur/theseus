import Theseus.Framework.Discover
import Coordinates

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Signed.Down
cpp_discover program "_Z7descendPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun _ _ a v => v = .unit ∧ Each a (fun i x => x = i))
#print axioms correct
end Signed.Down

namespace Signed.Band
cpp_discover program "_Z4bandPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies (fun _ _ _ => False)
  ensures (fun xs _ a v => a = xs ∧ v = .num xs.length)
#print axioms correct
end Signed.Band
