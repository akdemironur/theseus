import DischargeTests
namespace DischargeTests

def limitShape := PairTree 7 ∧ PairTree 6 ∧ PairTree 5 ∧ PairTree 4 ∧
  PairTree 3 ∧ PairTree 2 ∧ PairTree 1

theorem atLimit : True → limitShape := by
  cpp_discharge against (True → limitShape) | intro _ | (repeat' apply And.intro) | trivial

theorem overLimit : True → (True ∧ limitShape) := by
  reject_discharge "exceeds 256 nodes" =>
    cpp_discharge against (True → (True ∧ limitShape)) | intro _ | (repeat' apply And.intro) | trivial
  exact fun h => ⟨h,atLimit h⟩

#print axioms atLimit
#print axioms overLimit
end DischargeTests
