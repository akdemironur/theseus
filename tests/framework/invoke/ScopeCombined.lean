import PairedPublic

namespace InvokeCases
open Combined.Native ProjectedScope

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_invoke CombinedAB consumer (Pair.ab, Pair.clientAB, "main", 512) :
  forward.requiresPair ab => forward.answer

end InvokeCases
