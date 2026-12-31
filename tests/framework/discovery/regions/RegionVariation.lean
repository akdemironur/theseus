import Theseus.Framework.RegionDiscover
import Variation

open Theseus Framework Framework.Buffer Framework.Buffer.Mutable Logic

namespace Demo.Variation

cpp_discover_regions program "_Z10group_highiPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  modifies allCells
  ensures (fun xs k a v => ∃ r : Nat, v = .num r ∧ r ≤ xs.length ∧ a.Perm xs ∧
    Each a (fun j x => (j < r → x ≤ k) ∧ (r ≤ j → k < x)))

#print axioms correct

end Demo.Variation
