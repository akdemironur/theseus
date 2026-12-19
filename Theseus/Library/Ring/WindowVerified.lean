import Theseus.Library.Ring.Client
import Theseus.Library.Ring.Implementation
import Theseus.Library.Ring.Links
import Theseus.Library.Ring.WindowSite
import Theseus.Logic.Linking
import Theseus.Logic.Normal

namespace Theseus.Library.Ring
open Logic

theorem verifiedWindow : VerifiedMain window (· = 20) (fun _ => False) :=
  Linked.link linkWindow implementation (Client.callerWindow Client.entryWindowBody)

theorem safeWindow : NormalResult window 20 := verifiedWindow.normal

theorem onlyWindow {o : Outcome} (path : OutcomeOf window o) : o = .normal 20 :=
  verifiedWindow.only path

end Theseus.Library.Ring
