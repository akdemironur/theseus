import Theseus.Applications.OwnerLaunchA
import Theseus.Applications.OwnerLaunchB
import Theseus.Applications.Owner
import Theseus.Library.Unique.ClientEntry

namespace Theseus.Applications.Owning.Launch
open Logic Library.Unique

theorem verifiedA : VerifiedMain programA (· = 42) (fun _ => False) :=
  callerA entryA (Owner.implementation linkA)

theorem verifiedB : VerifiedMain programB (· = 20) (fun _ => False) :=
  callerB entryB (Owner.implementation linkB)

end Theseus.Applications.Owning.Launch
