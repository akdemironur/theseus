import DerivedCombined
import CombinedTotal
import CombinedDeclare
import BridgeMode

namespace DerivedPair
open Combined.Native

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

open scoped ContractBridge in
cpp_install Consumer consumer (Pair.clientAB,projected.result) :
  Owner.Client.Complete Pair.clientAB projected.result projected.slots (projected.history ab.b)
  from [CombinedMethods, CombinedTotal, OwnerBindings, CombinedDeclare]
  via Owner.Client.Complete.verified

#print axioms Consumer.installed
#print axioms Consumer.verified
#print axioms Consumer.safe
#print axioms Consumer.outcome
end DerivedPair
