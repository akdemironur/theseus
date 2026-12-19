import Theseus.Applications.OwnerClientA
import Theseus.Applications.OwnerClientB
import Theseus.Applications.OwnerClientC
import Theseus.Applications.Owner
import Theseus.Library.Unique.Links

namespace Theseus.Applications.Owning
open Logic Library Library.Unique Framework.Automatic

theorem linked : Header.Linked library interleaved := by
  constructor <;> first | rfl | decide

theorem completeA : Complete programA 42 := first (Owner.implementation linkA)
theorem completeB : Complete programB 20 := second (Owner.implementation linkB)
theorem completeC : Complete interleaved 47 := alternate (Owner.implementation linked)

theorem verifiedA : VerifiedMain programA (· = 42) (fun _ => False) := completeA.verified
theorem verifiedB : VerifiedMain programB (· = 20) (fun _ => False) := completeB.verified
theorem verifiedC : VerifiedMain interleaved (· = 47) (fun _ => False) := completeC.verified

end Theseus.Applications.Owning
