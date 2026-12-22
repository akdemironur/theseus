import StrongDiscover
import ShiftProgram

namespace Args.Threshold
cpp_discover_scalar Shift.program "_Z9thresholdiPKiii"
  requires (fun xs x => xs.length ≤ 2147483647 ∧ xs.Pairwise (· ≤ ·) ∧
    -2147483648 ≤ x 0 + x 1 ∧ x 0 + x 1 ≤ 2147483647)
  ensures (fun xs x => xs.findIdx (fun y => decide (x 0 + x 1 ≤ y)))
#print axioms correct
end Args.Threshold
