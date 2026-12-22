import StrideHistory
import StrideLink
import RemoveMode
import Theseus.Framework.AuxiliaryMode

namespace Theseus.Tests.StrideClient
open Templates InferStride StrideHistory

theorem generated : Restore := by
  intro xs
  fail_if_success cpp_aux_lookup
  cpp_aux

theorem withLog (arm : Facts .stride) : Linked := install (ordered generated) arm
theorem assistedBody : Linked := by infer_all .stride using withLog
theorem assistedMain : Main := close assistedBody

#print axioms generated
#print axioms assistedMain
end Theseus.Tests.StrideClient
