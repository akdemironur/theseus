import StrongDiscover
import Program

namespace Direct.Count
cpp_discover_scalar Demo.program "_Z11count_equalPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs k => xs.count k)
#print axioms correct
end Direct.Count
