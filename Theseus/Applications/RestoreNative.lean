import Theseus.Applications.RestoreOpen
import Theseus.Applications.RestoreActivatedLink

namespace Theseus.Applications.Restoration
open Logic

theorem launch : VerifiedMain restore (fun z => z = 79 ∨ z = 83) (fun _ => False) :=
  caller activated

end Theseus.Applications.Restoration
