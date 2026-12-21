import tests.framework.invoke.Combined
import CombinedTotal
import CombinedDeclare

namespace InvokeCases
open Combined.Native

set_option maxHeartbeats 5000000
cpp_install CombinedAB consumer (Pair.clientAB, 7) :
  Owner.Client.Complete Pair.clientAB 7 19 (entries ab.b)
  from [CombinedMethods, CombinedTotal, OwnerBindings, CombinedDeclare]
  via Owner.Client.Complete.verified

end InvokeCases
