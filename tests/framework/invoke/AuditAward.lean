import tests.framework.invoke.Check
import tests.framework.invoke.Award

namespace InvokeCases
open Lean Theseus Theseus.Logic Theseus.Library.Tutorial Theseus.Tests

#cpp_result Award (library,program,42,"_Z5awardRi")
#cpp_expect Award.body : ∀ {p}, Header.Linked library p →
  ∀ n, Fits n → Fits ((n+3)*2) → RefSpec p "award" n (n+3) ((n+3)*2)
#cpp_expect Award.caller : Spec program → VerifiedMain program (· = 42) (fun _ => False)

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [`Theseus.Library.Tutorial.implementation,`Theseus.Library.Tutorial.verified,
    `Theseus.Library.Tutorial.exact_result,`Theseus.Library.Tutorial.witness]
  Check.verify env `InvokeCases.Award banned [``Award.linked]
  checkModules env [`tests.framework.invoke.Award] banned [``Award.caller,``Award.safe]
  checkPass env [``Award.body] [``program,``Award.witness] [``library]

end InvokeCases
