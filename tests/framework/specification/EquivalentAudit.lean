import DebitEquivalent
import DebitSurvival
import tests.framework.KernelDeps

namespace Debit
open Lean Theseus Tests Framework Framework.SpecCheck

set_option maxHeartbeats 6000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkPass env [``main] [``paid,``survived,``run,``initial_sound,`Theseus.Library.Execution]
    [``sameObservations,``effect,``specification,``client,``Definition.refSpec,
     ``candidate,``exactly,``program]
  checkPass env [``survived] [``sameObservations,``effect,``specification,``client,``main]
    [``paid,``Library.Execution.witness,``Source.actualOfOutcome,``program]

end Debit
