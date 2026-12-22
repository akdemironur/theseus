import tests.framework.invoke.isolated.IsolatedQueue
import Theseus.Framework.InvokeInstall
import tests.framework.invoke.Queue
import Theseus.Applications.QueueAPI

namespace InvokeCases.Isolated
open Theseus.Library.Queue

cpp_install Queue (clientA, 0) : CertifiedSpec clientA concrete from
  [Theseus.Applications.QueueAPI, Theseus.Applications.QueueTransitions,
   Theseus.Applications.QueueEnd] via CertifiedSpec.sequential

end InvokeCases.Isolated
