import StrongDiscover
import Variants

namespace Direct.After
cpp_discover_scalar Demo.Variants.program "_Z5afteriiPKi"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·))
  ensures (fun xs k => xs.findIdx (fun x => decide (k < x)))
#print axioms correct
end Direct.After
