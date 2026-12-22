import StrongDiscover
import ScalarInputs

namespace Args.Offset
cpp_discover_scalar Sample.program "_Z6offsetiiPKiii"
  requires (fun xs x => xs.length ≤ 2147483647 ∧ -2147483648 ≤ x 0 ∧ x 0 + xs.length ≤ 2147483647)
  ensures (fun xs x => x 0 + xs.countP (fun y => decide (y < x 1 ∨ x 2 ≤ y)))
#print axioms correct
end Args.Offset
