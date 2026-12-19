import Program
import Theseus.Framework.CountedMode
open Theseus Theseus.Logic
namespace Budget

theorem client (contract : ∀ x k : Int, Fits x → 0 ≤ k → k ≤ 2147483647 →
    Fits (x-2*k) → CountEffect program (countedName "settle") x k (x-2*k)) :
    VerifiedMain program (· = 16) (fun _ => False) := by
  cpp_client

end Budget
