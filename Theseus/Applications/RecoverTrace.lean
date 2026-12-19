import Theseus.Applications.RestoreDispatch
import Theseus.Library.Guard.Recovered

namespace Theseus.Applications.Restoration
open Logic Framework Framework.Resumption Library.Guard

theorem sample (api : AttemptAt recovered) (φ : Word → Outcome → Prop)
    (onThrow : φ [Logic.Guard.event] (.normal 38))
    (onReturn : φ [Logic.Guard.event] (.normal 193)) :
    Prove recovered φ := by cpp_client

end Theseus.Applications.Restoration
