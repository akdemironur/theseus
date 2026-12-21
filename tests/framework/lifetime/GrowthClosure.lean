import GrowthDeps
import tests.framework.AuditModules

namespace GrowthReplay.Audit
open Lean Theseus Tests

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  checkModules (← getEnv) [`Theseus.Framework.LifetimeGrowth,
      `GrowthOperation,`GrowthPrefix,`GrowthActive,`GrowthRollback,`GrowthProvider,
      `GrowthClient,`GrowthLink,`GrowthWitness,`GrowthCases]
    [] [``exactAnswer,``verified,``GrowthReplay.unwind,``GrowthReplay.retire,``noStrongBudget]

end GrowthReplay.Audit
