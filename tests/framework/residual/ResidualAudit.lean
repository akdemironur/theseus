import ResidualControls
import tests.framework.AuditParts

namespace ResidualCases
open Lean Theseus Tests Framework Framework.Residual

#print axioms selected
#print axioms complete
#print axioms sound
#print axioms applyGuard
#print axioms eraseBuilt
#print axioms queueBuilt
#print axioms interpretedErase
#print axioms normalizedErase
#print axioms specializedErase
#print axioms interpretedQueue
#print axioms normalizedQueue
#print axioms specializedQueue
#print axioms alternatives
#print axioms wrongSkeleton
#print axioms missingBranch
#print axioms refused

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let source := [``InvokeCases.erase,``Library.Queue.library]
  let selectors := [``specialize,``selectRow,``statement,``Revalidate.focus]
  let emitted := [``eraseRows,``queueRows]
  let cases := [``interpretedErase,``normalizedErase,``interpretedQueue,``normalizedQueue]
  checkPass env (emitted ++ [``resumeAt]) (source ++ selectors ++ [``interpret,``CoreLife.outgoing])
    [``Row.test,``Row.enter,``Row.emit,``Row.run]
  checkPass env cases (emitted ++ [``specialize,``compiled,``Normalize.prepare])
    (source ++ [``direct,``selected,``Revalidate.focus,``transition,``CoreLife.outgoing])
  checkPass env [``specializedErase,``specializedQueue] (cases ++ [``direct,``Normalize.prepare])
    (source ++ emitted ++ selectors ++ [``compiled,``eraseBuilt,``queueBuilt,``sound,``applyRow])
  checkPass env [``alternatives,``missingBranch,``refused] cases
    (source ++ emitted ++ [``applyGuard,``Logic.To.choose,``Logic.To.wp,``dropYes])
  let parts := [`Theseus.Framework.Residual,`Theseus.Framework.ResidualMode,
    `ResidualPrograms,`ResidualOperations,`ResidualControls]
  checkParts env parts [] (cases ++ emitted ++ [``wrongSkeleton,``missingBranch])
  for name in parts do
    let some idx := env.header.moduleNames.idxOf? name | throwError "missing module {name}"
    let data := env.header.moduleData[idx]!
    logInfo m!"{name} declarations={data.constants.size} directImports={data.imports.size}"

end ResidualCases
