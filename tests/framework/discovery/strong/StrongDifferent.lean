import StrongDiscover
import Distinct

namespace Direct.Different
cpp_discover_scalar Demo.Distinct.program "_Z14different_fromiiPKi"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs k => xs.countP (fun x => decide (x ≠ k)))
#print axioms correct
end Direct.Different
