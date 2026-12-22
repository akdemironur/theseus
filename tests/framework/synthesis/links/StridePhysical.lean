import StrideLink
import StrideSchedule
import RemoveMode

namespace Theseus.Tests.StrideClient
open Templates InferStride

theorem projected (arm : Facts .stride) : Linked := install StrideSchedule.ledger arm
theorem physicalBody : Linked := by infer_all .stride using projected
theorem physicalMain : Main := close physicalBody

#print axioms physicalMain
end Theseus.Tests.StrideClient
