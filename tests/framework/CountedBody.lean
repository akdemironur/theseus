import Program
import Theseus.Framework.CountedMode
open Theseus Theseus.Logic Theseus.Framework
namespace Budget

theorem settle (op : ∀ x : Int, Fits x → Fits (x-2) → RefSpec program "debit" x (x-2) (x-2))
    (x k : Int) (_fit : Fits x) (_nonneg : 0 ≤ k) (_bound : k ≤ 2147483647)
    (_room : Fits (x-2*k)) :
    Counted.Annotated program (countedName "settle") x k (x-2*k) (fun r => x-2*(k-r)) := by
  cpp_verify

end Budget
