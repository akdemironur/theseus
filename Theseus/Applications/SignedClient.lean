import Theseus.Framework.Client
import Theseus.Applications.SignedProgram

namespace Theseus.Applications
open Logic

theorem signedCaller (spec : ∀ n : Int, Fits n → Fits (n - 1) →
    cpp_ref signedProgram "lower" [n ↦ n - 1] returns (n - 1)) :
    VerifiedMain signedProgram (· = 20) (fun _ => False) := by
  cpp_client

end Theseus.Applications
