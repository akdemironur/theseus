import tests.framework.lowering.Controls
import tests.framework.lowering.Direct
import tests.framework.AuditModules

namespace Theseus.Tests.Lowering
open Lean Framework Framework.Lower

#print axioms Prefix.simulate
#print axioms Certificate.safe
#print axioms Certificate.partialPost
#print axioms continue_once
#print axioms return_skips
#print axioms Controls.actualSteps
#print axioms Controls.naiveSteps

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let emitter := [``Fn.emit,``Cmd.code,``Config.image,``Theseus.unwind,
    ``Theseus.applyCast,``Theseus.applyUnary,``Theseus.Step,``Theseus.Stmt,
    `Theseus.Frontend,`Theseus.Machine,``program]
  checkModules env [`Theseus.Framework.Lower,`LowerTyped] emitter
    [``next,``Lower.runCmd,``exitPath,``Memory.reserveLocal,``Memory.initScalar,``Memory.load,
     ``Memory.member,``unaryOp,``binaryOp,``sum,``find]
  checkPass env [``selectionRead] [``loweringRead,``Fn.emit,``Test.emit] [``Occurrence.Node.atPath]
  checkPass env [``loweringRead] (``selectionRead :: ``Occurrence.Node.atPath :: emitter) []
  checkPass env [``Direct.sumSimulation,``Direct.findSimulation]
    [``Certificate,``Algorithm.Checked,``sumOK,``findOK] [``Prefix.simulate,``program]
  checkPass env [``sumSimulation,``findSimulation] [`Theseus.Tests.Lowering.Direct]
    [``Prefix.simulate,``Certificate.simulate,``Algorithm.Checked,``Binding.Holds,
      ``selectionRead,``loweringRead,``program,``program_declarations]
  checkModules env [`Theseus.Framework.LowerScopes,`Theseus.Framework.LowerTarget,
    `Theseus.Framework.LowerProof,`Theseus.Framework.LowerCheck,`Theseus.Framework.LowerControl,
    `LowerSource,`tests.framework.lowering.Select,`tests.framework.lowering.Check,
    `tests.framework.lowering.Direct,`tests.framework.lowering.Witness,
    `tests.framework.lowering.Controls] [`Theseus.Frontend,`Theseus.Machine]
    [``sumCondition,``findCondition,``sumResult,``findResult,``faultReached,
     ``Controls.sumSwapped,``Controls.findSwapped,``Controls.castRejected,``Controls.flatRejected,
     ``Controls.staleIncluded,``Controls.staleLayout,``Controls.incrementRejected,
     ``Controls.omittedOrder,``Controls.noIncrementAfterReturn,``Controls.hiddenFault,``Controls.hiddenReadRejected,
     ``Controls.actualSteps,``Controls.naiveSteps,``continue_once,``return_skips]

run_meta do
  for (direct,certified) in [(``Direct.sumSimulation,``sumSimulation),
      (``Direct.findSimulation,``findSimulation)] do
    unless ← Meta.isDefEq (← getConstInfo direct).type (← getConstInfo certified).type do
      throwError "changed endpoint {direct} {certified}"
    logInfo m!"matched {direct} with {certified}"

end Theseus.Tests.Lowering
