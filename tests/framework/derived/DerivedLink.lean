import DerivedCombined
import CombinedTotal
import DerivedProvider

namespace DerivedPair
open Theseus Theseus.Logic Combined.Native

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

cpp_install Consumer consumer (Pair.clientAB,projected.result) :
  Owner.Client.Complete Pair.clientAB projected.result projected.slots (projected.history ab.b)
  from [CombinedMethods, CombinedTotal, OwnerBindings, DerivedProvider]
  via Owner.Client.Complete.verified

#print axioms Consumer.installed
#print axioms Consumer.verified
#print axioms Consumer.safe
#print axioms Consumer.outcome

end DerivedPair
