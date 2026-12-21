import tests.framework.lowering.ExitSites
import tests.framework.AuditModules

namespace Theseus.Tests.Lowering.ExitSites
open Lean Framework Framework.Lower

#print axioms sumPassage
#print axioms findPassage

/- Each application uses its own selected function and post-dispatch
   simulation. Both must compose the two control laws. Neither can use
   the prior terminal theorem or the coarser marked snapshots. -/
set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``sumTrace,``findTrace,``sumResult,``findResult,``normal_path,
    ``snapshot,``Controls.actualRetest,``Controls.actualSteps,``Controls.naiveSteps,
    `Theseus.Tests.Lowering.Direct,`Theseus.Frontend,`Theseus.Machine]
  let required := [``continue_once,``return_skips,``travel_path,``Prefix.simulate,
    ``Certificate.simulate,``Move.matches,``Memory.leave,``Memory.load,``unaryOp,
    ``Passage,``Stores,``Segment,``program_declarations]
  let sumOnly := [``sumPassage,``sumSimulation,``sumOK,``sumDef,``callSum,``flatSum,``sumDone]
  let findOnly := [``findPassage,``findSimulation,``findOK,``findDef,``callFind,``flatFind,``findDone]
  checkPass env [``sumPassage] (blocked ++ findOnly) (required ++ sumOnly)
  checkPass env [``findPassage] (blocked ++ sumOnly) (required ++ findOnly)
  checkModules env [`tests.framework.lowering.ExitSites] blocked (required ++ sumOnly ++ findOnly)
  logInfo "checked sumPassage and findPassage, both control laws and separate entry simulations"

end Theseus.Tests.Lowering.ExitSites
