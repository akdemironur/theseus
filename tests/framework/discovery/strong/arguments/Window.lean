import StrongDiscover
import ScalarInputs

namespace Args.Window
cpp_discover_scalar Sample.program "_Z6windowiPKiii"
  requires (fun xs _ => xs.length ≤ 2147483647)
  ensures (fun xs x => xs.countP (fun y => decide (x 0 ≤ y ∧ y < x 1)))
#print axioms correct
end Args.Window
