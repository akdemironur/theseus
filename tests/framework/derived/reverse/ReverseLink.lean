import ReverseOpen
import CombinedTotal
import CombinedDeclare

namespace ReversePair
open Combined.Native

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_install Client consumer (Pair.clientBA, expected projection) :
  Owner.Client.Complete Pair.clientBA (expected projection) projection.slots (projection.history ba.b)
  from [CombinedMethods, CombinedTotal, OwnerBindings, CombinedDeclare]
  via Owner.Client.Complete.verified

#print axioms Client.installed
#print axioms Client.verified
#print axioms Client.safe
#print axioms Client.outcome

end ReversePair
