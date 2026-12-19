import Theseus.Applications.CircularWindow
import Theseus.Applications.CircularWeighted
import Theseus.Library.Ring.Recovery
import Theseus.Library.Ring.LinkedAPI
import Theseus.Logic.Normal

namespace Theseus.Applications.Circular
open Library.Ring Logic

theorem automaticWindow : VerifiedMain window (· = 20) (fun _ => False) :=
  callerWindow rfl windowAPI recover

theorem automaticWeighted : VerifiedMain weighted (· = 50) (fun _ => False) :=
  callerWeighted rfl rfl weightedAPI recover

theorem normalWindow : NormalResult window 20 := automaticWindow.normal
theorem normalWeighted : NormalResult weighted 50 := automaticWeighted.normal

end Theseus.Applications.Circular
