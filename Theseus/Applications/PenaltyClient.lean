import Theseus.Framework.Client
import Theseus.Trial.Program

namespace Theseus.Applications
open Logic

theorem penaltyCaller (spec : ∀ n : Int, Fits n →
    Fits ((if n < 20 then 20 - n else n - 20) * 3) →
    cpp_ref Trial.program "penalty" [n ↦ if n < 20 then 20 - n else n - 20]
      returns ((if n < 20 then 20 - n else n - 20) * 3)) :
    VerifiedMain Trial.program (· = 27) (fun _ => False) := by
  cpp_client

end Theseus.Applications
