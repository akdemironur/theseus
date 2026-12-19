import Theseus.Applications.RestoreDispatch

namespace Theseus.Applications.Restoration
open Logic Framework Framework.Resumption

theorem caller (api : Guard.AttemptSpec) :
    VerifiedMain restore (fun z => z = 79 ∨ z = 83) (fun _ => False) := by cpp_client

end Theseus.Applications.Restoration
