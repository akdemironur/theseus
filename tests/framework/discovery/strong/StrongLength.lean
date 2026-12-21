import StrongDiscover
import Variants

namespace Direct.Length
cpp_discover_scalar Demo.Variants.program "_Z11length_onlyPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs _ => xs.length)
#print axioms correct
end Direct.Length
