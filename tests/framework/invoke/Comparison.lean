import tests.framework.invoke.Public
import tests.framework.invoke.Controls
import tests.framework.invoke.ControlsCombined
import tests.framework.invoke.Diagnostics
import ConditionsLoop
import CombinedRealization
import Theseus.Library.Tutorial.Body

/-! The old proofs enter only after all invocations and installations.
The old array theorem was concrete. Compare it to the new theorem
instantiated at the checked program and link. -/
namespace InvokeCases.Comparison
open Lean Theseus Theseus.Tests

theorem buffer : clear erase := InvokeCases.Erase.body InvokeCases.Erase.linked
theorem sameSource : _root_.program = erase := rfl

run_meta do
  let pairs := [
    (``Public.award,``Award.caller),(``Public.erased,``InvokeCases.Erase.caller),
    (``Public.unique,``Unique.caller),(``Public.queue,``Queue.caller),
    (``Library.Tutorial.implementation,``Award.body),(``_root_.Erase.clearAll,``buffer),
    (``Applications.Owner.giveUp,``Unique.body),(``Applications.Bounded.push,``Queue.body),
    (``Combined.Native.clientAB,``CombinedAB.caller),
    (``Combined.Install.completeAB,``CombinedAB.installed)]
  for (old,now) in pairs do
    unless ← Meta.isDefEq (← getConstInfo old).type (← getConstInfo now).type do
      throwError "endpoint mismatch {old} {now}"
    logInfo m!"matched {old} with {now}"

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkModules env [`tests.framework.invoke.Public] [`InvokeCases.Unique,`InvokeCases.Award,
    `InvokeCases.Queue,`InvokeCases.Erase,`Theseus.Applications.Owner,
    `Theseus.Library.Queue.concrete,`Theseus.Library.Tutorial.implementation]
    [``Public.award,``Public.erased,``Public.unique,``Public.queue]
  checkModules env [`tests.framework.invoke.Controls,`tests.framework.invoke.ControlsCombined,
    `tests.framework.invoke.Diagnostics] [`Combined.Native.clientAB,`Combined.verify]
    [``Controls.wrongAward,``Controls.wrongErase,``Controls.wrongUnique,``Controls.wrongQueue,
      ``Controls.order,``Controls.reversed,``Diagnostics.repaired]

end InvokeCases.Comparison
