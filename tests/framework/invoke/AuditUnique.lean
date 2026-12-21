import tests.framework.invoke.Check
import tests.framework.invoke.InstallUnique

namespace InvokeCases
open Lean Theseus Theseus.Logic Theseus.Library.Unique Theseus.Applications.Owner Theseus.Tests

#cpp_result Unique (library,programB,20,releaseName)
#cpp_expect Unique.body : ∀ {p}, Header.Linked library p → Release p representation
#cpp_expect Unique.caller : ∀ {V}, Spec programB V → VerifiedMain programB (· = 20) (fun _ => False)
#cpp_expect Unique.installed : Spec programB representation

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [`Theseus.Applications.Owner.implementation,``giveUp,`Theseus.Applications.Owning.callerB,
    `Theseus.Library.Unique.witnessB,`Theseus.Library.Unique.exactB]
  Check.verify env `InvokeCases.Unique banned [``Unique.installed,``Unique.linked]
  checkModules env [`tests.framework.invoke.Unique,`tests.framework.invoke.PointerView,
    `tests.framework.invoke.InstallUnique] banned [``Unique.body,``Unique.safe]
  checkPass env [``Unique.caller] [``representation,``pointerView,``release,``giveUp] []
  checkPass env [``Unique.body] [``programB,``release,``giveUp,``Unique.witness]
    [``pointerView,``Framework.Invoke.Cell.commit]
  checkPass env [``Unique.installed] banned [``Unique.body,``release,``move,``assign,``destroy]

end InvokeCases
