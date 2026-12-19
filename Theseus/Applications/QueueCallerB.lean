import Theseus.Applications.QueuePublic
import Theseus.Library.Queue.B

namespace Theseus.Applications.Bounded
open Logic Library.Queue

theorem callerB {p : Program} {V : View} (entry : initial p = initial clientB)
    (spec : Spec p V) : VerifiedMain p (· = 20) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Bounded
