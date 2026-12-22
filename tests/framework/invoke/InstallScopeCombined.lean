import tests.framework.invoke.ScopeCombined
import OuterBinding
import PairedBinding

namespace InvokeCases
open Combined.Native ProjectedScope

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_install CombinedAB consumer (Pair.clientAB, forward.answer) :
  Owner.Client.Complete Pair.clientAB forward.answer forward.slots (forward.history ab.b)
  from [CombinedMethods, OuterBinding, OwnerBindings, PairedBinding]
  via Owner.Client.Complete.verified

end InvokeCases
