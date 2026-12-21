import Theseus.Framework.Invoke
import Theseus.Applications.QueuePublic
import Theseus.Library.Queue.A
import Theseus.Library.Queue.Library
import tests.framework.invoke.CircularView

namespace InvokeCases
open Theseus.Library.Queue Theseus.Logic.Indexed

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_invoke Queue (library, clientA, pushName, 1200, circular) :
  (fun p => PushWith Certified p concrete) => 0 under Spec

end InvokeCases
