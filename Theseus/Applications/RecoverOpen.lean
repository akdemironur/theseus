import Theseus.Applications.RestoreDispatch
import Theseus.Library.Guard.Recovered

namespace Theseus.Applications.Restoration
open Logic Framework Framework.Resumption Library.Guard

theorem checked (api : AttemptAt recovered) :
    Prove recovered (fun w o =>
      w = [Logic.Guard.event] ∧ (o = .normal 38 ∨ o = .normal 193)) := by cpp_client

end Theseus.Applications.Restoration
