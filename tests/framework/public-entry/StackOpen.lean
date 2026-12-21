import StackBody
import OpenModel
import Theseus.Framework.FiniteClient
import Theseus.Framework.PublicEntry

namespace StackCase
open Theseus Logic Framework Framework.Finite

set_option maxHeartbeats 25000000 in
open scoped Theseus.Framework.PublicEntry in
theorem caller {p : Program} (entry : PublicEntry p body) (spec : Interface BitStack.api p) :
    VerifiedMain p (· = 20120111) (fun _ => False) := by
  cpp_client finite using spec

end StackCase
