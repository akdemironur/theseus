import PairedPublic

namespace ProjectedScope
open Combined.Native
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

cpp_invoke AB consumer (Pair.ab, Pair.clientAB, "main", 512) :
  forward.requiresPair ab => forward.answer

end ProjectedScope
