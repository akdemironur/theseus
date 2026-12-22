import OpenEntry
import StackContract
import HiddenClient

namespace BitStack.Abstract
open Theseus Logic Framework Framework.Finite

def answer : Int := 20120111

set_option maxHeartbeats 25000000 in
theorem caller {p : Program} (entry : PublicEntry p entryBody)
    (publicAPI : Hidden contract p) :
    VerifiedMain p (· = answer) (fun _ => False) := by
  cpp_hidden_client using publicAPI

end BitStack.Abstract
