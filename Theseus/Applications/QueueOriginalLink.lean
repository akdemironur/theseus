import Theseus.Applications.QueueOriginalA
import Theseus.Applications.QueueOriginalB
import Theseus.Applications.QueueAPI
import Theseus.Library.Queue.Links

namespace Theseus.Applications.Bounded
open Library.Queue Logic

theorem compareA : VerifiedMain clientA (· = 0) (fun _ => False) :=
  originalA rfl (implementation linkA)

theorem compareB : VerifiedMain clientB (· = 20) (fun _ => False) :=
  originalB rfl (implementation linkB)

end Theseus.Applications.Bounded
