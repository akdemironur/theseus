import Theseus.Framework.Client
import Theseus.Applications.SignedProgram

namespace Theseus.Applications
open Logic

theorem signedDirect (spec : ∀ n, Fits n → Fits (n-1) →
    RefEffect signedProgram (refName "lower") n (n-1)) :
    VerifiedMain signedProgram (· = 20) (fun _ => False) := by
  cpp_client

end Theseus.Applications
