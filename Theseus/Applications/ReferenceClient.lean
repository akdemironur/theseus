import Theseus.Framework.Client
import Theseus.Logic.Programs

namespace Theseus.Applications
open Logic

theorem referenceCaller (spec : ∀ n : Int, Fits n → n < 2147483647 →
    cpp_ref reference "bump" [n ↦ n + 1] returns (n + 1)) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

end Theseus.Applications
