import Program
import Theseus.Framework.Reference
open Theseus Theseus.Logic
namespace Budget

theorem debit (x : Int) (_fit : Fits x) (_room : Fits (x-2)) :
    RefSpec program "debit" x (x-2) (x-2) := by
  cpp_verify

end Budget
