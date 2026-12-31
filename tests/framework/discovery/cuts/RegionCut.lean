import Theseus.Framework.RegionDiscover
import Program

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace DifferentCuts
cpp_discover_regions Demo.program "_Z11lower_boundPKiii"
  requires (fun xs k => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·) ∧
    xs.findIdx (fun x => decide (k < x)) = xs.length)
  modifies (fun _ _ _ => False)
  ensures (fun xs k a v => a = xs ∧ v = .num (xs.findIdx (fun x => decide (k ≤ x))))
#print axioms correct
end DifferentCuts
