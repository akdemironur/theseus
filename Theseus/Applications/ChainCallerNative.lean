import Theseus.Applications.ChainCallerOpen
import Theseus.Applications.ChainCallerSample
import Theseus.Applications.ChainAPI
import Theseus.Library.IntList.Links
import Theseus.Logic.Normal

namespace Theseus.Applications.Lists
open Logic Library.IntList Framework.Automatic

theorem link : Header.Linked library interleaved := by
  constructor <;> first | rfl | decide

theorem full : Complete program 42 := first (Nodes.implementation linked)
theorem other : Complete interleaved 17 := second (Nodes.implementation link)

theorem verified : VerifiedMain program (· = 42) (fun _ => False) := full.verified
theorem verifiedOther : VerifiedMain interleaved (· = 17) (fun _ => False) := other.verified
theorem safe : NormalResult program 42 := verified.normal
theorem safeOther : NormalResult interleaved 17 := verifiedOther.normal

end Theseus.Applications.Lists
