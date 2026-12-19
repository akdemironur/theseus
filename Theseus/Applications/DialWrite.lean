import Theseus.Framework.Reference
import Theseus.Trial.Dial.Program

namespace Theseus.Applications
open Logic Framework

theorem dialWrite (n : Int) (lo : 1 ≤ n) (hi : n ≤ 12) :
    Write Trial.Dial.program "rotate" n (if n < 8 then n + 5 else n - 7)
      (if n < 8 then n + 5 else n - 7) := by
  cpp_verify

end Theseus.Applications
