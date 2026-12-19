import Theseus.Framework.Reference
import Theseus.Applications.SignedProgram

namespace Theseus.Applications
open Logic Framework

theorem signedWrite (n : Int) (_fit : Fits n) (room : Fits (n-1)) :
    Write signedProgram "lower" n (n-1) (n-1) := by
  cpp_verify

end Theseus.Applications
