import Theseus.Applications.CircularOriginalWindow
import Theseus.Applications.CircularOriginalWeighted
import Theseus.Library.Ring.Implementation
import Theseus.Library.Ring.Links
import Theseus.Library.Ring.WindowSite
import Theseus.Library.Ring.WeightedSite
import Theseus.Logic.Linking

/-! Use exactly the entry premises of the launch comparison. -/
namespace Theseus.Applications.Circular
open Logic Library.Ring

theorem compareWindow : VerifiedMain window (· = 20) (fun _ => False) :=
  Linked.link linkWindow implementation (originalWindow Client.entryWindowBody)

theorem compareWeighted : VerifiedMain weighted (· = 50) (fun _ => False) :=
  Linked.link linkWeighted implementation (originalWeighted Client.entryWeightedBody rfl)

end Theseus.Applications.Circular
