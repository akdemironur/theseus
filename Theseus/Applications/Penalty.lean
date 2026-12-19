import Theseus.Framework
import Theseus.Trial.Program

namespace Theseus.Applications
open Logic

theorem penalty (n : Int) (input : Fits n)
    (price : Fits ((if n < 20 then 20 - n else n - 20) * 3)) :
    cpp_ref Trial.program "penalty" [n ↦ if n < 20 then 20 - n else n - 20]
      returns ((if n < 20 then 20 - n else n - 20) * 3) := by
  cpp_verify

end Theseus.Applications
