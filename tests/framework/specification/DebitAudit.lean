import DebitControls
import tests.framework.KernelDeps

namespace Debit
open Lean Theseus Tests Framework Framework.SpecCheck

set_option maxHeartbeats 6000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let witnesses := [``paid,``tookElse,``positive,``deadBranch,``sourceTook,
    ``probe,``run,``initial_sound,`Theseus.Library.Execution]
  checkPass env [``fixed] witnesses
    [``main,``effect,``specification,``client,``Logic.VerifiedMain.only,
     ``Definition.refSpec,``selected,``program]
  checkPass env [``contradiction,``excludedFive,``tooWeak,``noWrongObservation,
    ``noPromotion,``noSpuriousDefect,``disjoint] witnesses
    [``impossible,``clipped,``weak,``fixed,``refuted,``Checks,``Test.status]
  checkPass env [``positive,``deadBranch,``noInference] [``specification,``client,``main,``fixed]
    [``selected,``paid,``tookElse,``sourceTook,``probe,``Library.Execution.witness,
      ``Source.actualOfOutcome,``limit,``program]

end Debit
