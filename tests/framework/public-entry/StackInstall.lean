import StackOpen
import StackProgram
import OpenProvider
import EntryLink

namespace StackCase
open Theseus.Framework.Finite BitStack

theorem linked : Certified api header program 20120111 := by
  cpp_finite_link operations with caller entry body

end StackCase
