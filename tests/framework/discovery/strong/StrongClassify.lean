import StrongDiscover
import Development

namespace Direct.Classify
cpp_discover_scalar Examples.program "_Z8classifyPiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs _ => xs.length)
#print axioms correct
end Direct.Classify
