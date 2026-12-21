import Theseus.Framework.RangeClientMode
import EraseInput

/-! No provider or table import. The client calls clear_all on the
three interior integers and reads the entire five-element array. -/
namespace ResidualCases.Erase
open Theseus Logic InvokeCases

set_option maxRecDepth 32768 in
set_option maxHeartbeats 5000000 in
theorem caller (provided : Framework.Buffer.Contract erase "_Z9clear_allPii"
    (fun xs => xs.length ≤ 2147483647) (fun _ => 2) (fun xs => List.replicate xs.length 0)) :
    VerifiedMain erase (· = 17) (fun _ => False) := by
  cpp_client

#print axioms caller
end ResidualCases.Erase
