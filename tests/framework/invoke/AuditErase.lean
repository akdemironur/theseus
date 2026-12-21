import tests.framework.invoke.Check
import tests.framework.invoke.Erase

namespace InvokeCases
open Lean Theseus Theseus.Logic Theseus.Framework Theseus.Tests

#cpp_result Erase (Invoke.beforeMain erase,erase,17,"_Z9clear_allPii")
#cpp_expect Erase.body : ∀ {p}, Header.Linked (Invoke.beforeMain erase) p →
  Buffer.Contract p "_Z9clear_allPii" (fun xs => xs.length ≤ 2147483647)
    (fun _ => 2) (fun xs => List.replicate xs.length 0)
#cpp_expect Erase.caller : clear erase → VerifiedMain erase (· = 17) (fun _ => False)

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [`Theseus.Tests.Conditions,`Theseus.Tests.Loop]
  Check.verify env `InvokeCases.Erase banned [``Erase.linked]
  checkModules env [`tests.framework.invoke.Erase] banned [``Erase.caller,``Erase.safe]
  checkPass env [``Erase.body] [``Erase.witness] [``Buffer.implement,``Invoke.suffix]

end InvokeCases
