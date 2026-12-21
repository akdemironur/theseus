import Theseus.Framework.EmptyMode
import Positive1
import Positive2
import Positive3
import Positive4
import Positive5
import Positive6
import Positive7

namespace EmptyFirst
set_option maxHeartbeats 850000

cpp_allow_empty Demo.Transfer.Positive1 as extended1
cpp_allow_empty Demo.Transfer.Positive2 as extended2
cpp_allow_empty Demo.Transfer.Positive3 as extended3
cpp_allow_empty Demo.Transfer.Positive4 as extended4
cpp_allow_empty Demo.Transfer.Positive5 as extended5
cpp_allow_empty Demo.Transfer.Positive6 as extended6
cpp_allow_empty Demo.Transfer.Positive7 as extended7

#print axioms extended1
#print axioms extended2
#print axioms extended3
#print axioms extended4
#print axioms extended5
#print axioms extended6
#print axioms extended7
end EmptyFirst
