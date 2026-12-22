import Theseus.Framework.Discover
import Development

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Witnessed.Weight
cpp_discover Examples.program "_Z5weighPii"
  requires (fun xs _ => xs.length ≤ 1073741823)
  modifies (fun _ _ _ => False)
  ensures (fun xs _ a v => a = xs ∧ ∃ t : Nat, v = .num t ∧ xs.length ≤ t ∧
    t ≤ 2 * xs.length ∧ t = xs.length + xs.countP (fun x => decide (x < 0)))
#print axioms correct
end Witnessed.Weight
