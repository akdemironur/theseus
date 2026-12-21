import StrongDiscover
import Variants

namespace Direct.Below
cpp_discover_scalar Demo.Variants.program "_Z5belowiPKii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs k => xs.countP (fun x => decide (x < k)))
#print axioms correct
end Direct.Below
