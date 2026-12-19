import Theseus.Framework.Client
import Theseus.Trial.Dial.Program

namespace Theseus.Applications
open Logic

theorem dialCaller (spec : ∀ n : Int, 1 ≤ n → n ≤ 12 →
    cpp_ref Trial.Dial.program "rotate" [n ↦ if n < 8 then n + 5 else n - 7]
      returns (if n < 8 then n + 5 else n - 7)) :
    VerifiedMain Trial.Dial.program (· = 15) (fun _ => False) := by
  cpp_client

end Theseus.Applications
