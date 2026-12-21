import PairedPublic

namespace ProjectedScope
open Combined.Native
set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

cpp_invoke BA consumer (Pair.ba, Pair.clientBA, "main", 512) :
  reverse.requiresPair ba => reverse.answer

end ProjectedScope
