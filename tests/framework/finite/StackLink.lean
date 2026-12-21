import StackClient
import StackProvider
import Theseus.Framework.FiniteLink

namespace BitStack
open Theseus.Framework.Finite

theorem linked : Certified api header program answer := by
  cpp_finite_link operations with caller

end BitStack
