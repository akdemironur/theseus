import Theseus.Framework.EmptyMode
import Cut
import Observe
import Exploration
import Strength
import Signed
import TrialPositive5
import TrialPositive7

/-! Extend the public contract-only proofs without changing any of their
    hypotheses, inferred annotations, per-function costs or results. -/
namespace EmptyExtensions
set_option maxHeartbeats 850000

cpp_allow_empty IndependentCount as countEqual
cpp_allow_empty IndependentCut as lowerBound
cpp_allow_empty Examples.Back as backward
cpp_allow_empty Examples.Gap as gap
cpp_allow_empty Examples.Classify as classify
cpp_allow_empty Examples.Reload as reload
cpp_allow_empty Examples.Overshoot as overshoot
cpp_allow_empty Examples.Weight as weight
cpp_allow_empty Strength.Affine as expand
cpp_allow_empty Strength.Content as shift
cpp_allow_empty Strength.TwoEnds as mirror
cpp_allow_empty Signed.Down as descend
cpp_allow_empty Signed.Band as band
cpp_allow_empty Demo.Transfer.Positive5 as rotateLeft
cpp_allow_empty Demo.Transfer.Positive7 as uniform

#print axioms countEqual
#print axioms lowerBound
#print axioms backward
#print axioms gap
#print axioms classify
#print axioms reload
#print axioms overshoot
#print axioms weight
#print axioms expand
#print axioms shift
#print axioms mirror
#print axioms descend
#print axioms band
#print axioms rotateLeft
#print axioms uniform

end EmptyExtensions
