import StrongDiscover
import Program

namespace Direct.Lower
cpp_discover_scalar Demo.program "_Z11lower_boundPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·))
  ensures (fun xs k => xs.findIdx (fun x => decide (k ≤ x)))
#print axioms correct
end Direct.Lower
