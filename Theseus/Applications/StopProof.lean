import Theseus.Framework.BoundaryMode
import Theseus.Applications.StopStrict
import Theseus.Applications.StopPermitted
import Theseus.Applications.StopGate
import Theseus.Applications.StopDeclined

namespace Theseus.Applications.Stop
open Framework.Boundary Logic

theorem atFunction : Verified strict 38 (.stopped reason) := by cpp_boundary
theorem atCtor : Verified gate 17 (.stopped reason) := by cpp_boundary
theorem catchFunction : Verified permitted 38 (.caught 38) := by cpp_boundary
theorem catchCtor : Verified declined 17 (.caught 34) := by cpp_boundary

theorem strictMain : VerifiedMain strict (fun _ => False) (· = reason) := atFunction.stopped
theorem gateMain : VerifiedMain gate (fun _ => False) (· = reason) := atCtor.stopped
theorem permittedMain : VerifiedMain permitted (· = 38) (fun _ => False) := catchFunction.caught
theorem declinedMain : VerifiedMain declined (· = 34) (fun _ => False) := catchCtor.caught

end Theseus.Applications.Stop
