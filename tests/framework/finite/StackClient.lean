import StackProgram
import StackModel
import Theseus.Framework.FiniteClient

namespace BitStack
open Theseus Logic Framework.Finite

set_option maxHeartbeats 25000000 in
theorem caller (publicAPI : Interface api program) :
    VerifiedMain program (· = answer) (fun _ => False) := by
  cpp_client finite using publicAPI

end BitStack
