import Theseus.Applications.QueuePublic
import Theseus.Library.Queue.A

namespace InvokeCases.Isolated
open Theseus Theseus.Logic

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem Queue.caller {V} (contract : Library.Queue.Spec Library.Queue.clientA V) :
    VerifiedMain Library.Queue.clientA (· = 0) (fun _ => False) := by
  cpp_client

end InvokeCases.Isolated
