import Theseus.Framework
import Theseus.Applications.SignedProgram

namespace Theseus.Applications
open Logic

theorem signedUpdate (n : Int) (_input : Fits n) (room : Fits (n - 1)) :
    cpp_ref signedProgram "lower" [n ↦ n - 1] returns (n - 1) := by
  cpp_verify

end Theseus.Applications
