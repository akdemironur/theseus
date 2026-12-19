import AppProgram
import Contract

namespace App
open Theseus Theseus.Logic

theorem caller (spec : Spec program) : VerifiedMain program (· = 20) (fun _ => False) := by
  cpp_client

end App
