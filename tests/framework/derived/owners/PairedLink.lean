import PairedOpenAB
import PairedOpenBA
import CombinedTotal
import PairedBinding

namespace ProjectedScope
open Combined.Native

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

cpp_install AB consumer (Pair.clientAB, forward.answer) :
  Owner.Client.Complete Pair.clientAB forward.answer forward.slots (forward.history ab.b)
  from [CombinedMethods, CombinedTotal, OwnerBindings, PairedBinding]
  via Owner.Client.Complete.verified

cpp_install BA consumer (Pair.clientBA, reverse.answer) :
  Owner.Client.Complete Pair.clientBA reverse.answer reverse.slots (reverse.history ba.b)
  from [CombinedMethods, CombinedTotal, OwnerBindings, PairedBinding]
  via Owner.Client.Complete.verified

end ProjectedScope
