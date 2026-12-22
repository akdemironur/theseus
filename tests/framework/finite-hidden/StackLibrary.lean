import StackHeader
import StackRepresentation
import Theseus.Framework.FiniteMode

namespace BitStack.Abstract
open Theseus Framework.Finite

set_option maxHeartbeats 25000000 in
theorem operations {p : Program} (link : Header.Linked header p) : Provider api p := by
  cpp_verify finite using link

end BitStack.Abstract
