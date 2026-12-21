import StackProgram
import OpenClient
import OpenProvider
import EntryLink

namespace BitStack
open Theseus.Framework.Finite

theorem linked : Certified api header program answer := by
  cpp_finite_link operations with caller entry entryBody

end BitStack
