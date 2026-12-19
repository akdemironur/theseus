import Theseus.Applications.QueueCallerA
import Theseus.Applications.QueueCallerB
import Theseus.Applications.QueueAPI
import Theseus.Library.Queue.Links

namespace Theseus.Applications.Bounded
open Library.Queue Logic

theorem automaticA : VerifiedMain clientA (· = 0) (fun _ => False) :=
  callerA rfl (implementation linkA)

theorem automaticB : VerifiedMain clientB (· = 20) (fun _ => False) :=
  callerB rfl (implementation linkB)

end Theseus.Applications.Bounded
