import StrongDiscover
import Development

namespace Direct.Reload
cpp_discover_scalar Examples.program "_Z9countdownPii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun _ _ => 0)
#print axioms correct
end Direct.Reload
