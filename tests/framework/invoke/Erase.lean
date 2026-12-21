import Theseus.Framework.Invoke
import EraseInput

namespace InvokeCases
open Theseus Theseus.Framework

abbrev clear (p : Program) :=
  Buffer.Contract p "_Z9clear_allPii" (fun xs => xs.length ≤ 2147483647)
    (fun _ => 2) (fun xs => List.replicate xs.length 0)

cpp_invoke Erase (Invoke.beforeMain erase, erase, "_Z9clear_allPii", 400,
  some (Invoke.suffix 0)) : clear => 17

end InvokeCases
