import Theseus.Framework
import Theseus.Trial.Dial.Program

namespace Theseus.Applications
open Logic

theorem rotate (n : Int) (lo : 1 ≤ n) (hi : n ≤ 12) :
    cpp_ref Trial.Dial.program "rotate" [n ↦ if n < 8 then n + 5 else n - 7]
      returns (if n < 8 then n + 5 else n - 7) := by
  cpp_verify

end Theseus.Applications
