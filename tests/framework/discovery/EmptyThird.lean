import Theseus.Framework.EmptyMode
import FinalPositive1
import FinalPositive2
import FinalPositive3
import FinalPositive4
import FinalPositive5
import FinalPositive6

namespace EmptyThird
set_option maxHeartbeats 850000

cpp_allow_empty Demo.Transfer.Positive1 as extended1
cpp_allow_empty Demo.Transfer.Positive2 as extended2
cpp_allow_empty Demo.Transfer.Positive3 as extended3
cpp_allow_empty Demo.Transfer.Positive4 as extended4
cpp_allow_empty Demo.Transfer.Positive5 as extended5
cpp_allow_empty Demo.Transfer.Positive6 as extended6

#print axioms extended1
#print axioms extended2
#print axioms extended3
#print axioms extended4
#print axioms extended5
#print axioms extended6
end EmptyThird
