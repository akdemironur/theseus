import Theseus.Applications.QueuePublic
import Theseus.Library.Queue.A

namespace Theseus.Applications.Bounded
open Logic Library.Queue

theorem callerA {p : Program} {V : View} (entry : initial p = initial clientA)
    (spec : Spec p V) : VerifiedMain p (· = 0) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Bounded
