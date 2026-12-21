import Theseus.Framework.EmptyMode
import TrialPositive1
import TrialPositive2
import TrialPositive3
import TrialPositive4
import TrialPositive6
import TrialPositive8

namespace EmptySecond
set_option maxHeartbeats 850000

cpp_allow_empty Demo.Transfer.Positive1 as extended1
cpp_allow_empty Demo.Transfer.Positive2 as extended2
cpp_allow_empty Demo.Transfer.Positive3 as extended3
cpp_allow_empty Demo.Transfer.Positive4 as extended4
cpp_allow_empty Demo.Transfer.Positive6 as extended6
cpp_allow_empty Demo.Transfer.Positive8 as extended8

#print axioms extended1
#print axioms extended2
#print axioms extended3
#print axioms extended4
#print axioms extended6
#print axioms extended8
end EmptySecond
