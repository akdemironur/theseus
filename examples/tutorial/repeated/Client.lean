import AppProgram
import Contract

namespace App
open Theseus Theseus.Logic

theorem caller (spec : Spec program) : VerifiedMain program (· = 14) (fun _ => False) := by
  cpp_client

end App
