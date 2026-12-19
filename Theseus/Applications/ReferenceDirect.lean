import Theseus.Framework.Client
import Theseus.Logic.Programs

namespace Theseus.Applications
open Logic

theorem referenceDirect (spec : BumpSpec reference) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_client

end Theseus.Applications
