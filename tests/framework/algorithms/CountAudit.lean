import CountControls
import CountPositions
import CountCallAudit
import tests.framework.AuditModules

namespace Theseus.Tests.CountAudit
open Lean Framework.Algorithm Framework.Algorithm.Count CountSelection

#print axioms CountRuns.contract
#print axioms CountRuns.witness
#print axioms CountExpressions.rule
#print axioms CountExpressions.witness
#print axioms CountControls.access
#print axioms CountControls.changedOperator
#print axioms CountControls.missingOrder

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let ban := [`Theseus.Tests.CountControls,`Theseus.Tests.SeekSchema,
    `Theseus.Library.Search.implementation,`Theseus.Applications.Seek]
  checkPass env [``CountRuns.contract] ban [``accepted,``linked,``Accepted.implementation,
    ``Accepted.provider,``Accepted.objectAccess,``Accepted.objectTest,``Accepted.objectMove,
    ``Operations.generic,``Operations.invoke,``Operations.traverse,``Operations.body,
    ``Operations.branch,``Operations.compare,``Ready.increment,``Ready.observe,``Ready.finish,
    ``Final.restore,``Accepted.launch]
  checkPass env [``CountExpressions.rule] ban [``CountExpressions.site,``CountExpressions.operands,
    ``Spec.apply,``Accepted.implementation,``Operations.traverse]
  checkPass env [``CountExpressions.witness] ban [``Operations.evaluate,``Logic.Arguments.call3_last,
    ``CountExpressions.prepared,``Operations.traverse,``Framework.LifetimeComposition.progress]
  checkPass env [``CountControls.access] [] [``Checked.atHole,``Checked.applyAt,
    ``exactSelection,``Accepted.provider]
  checkModules env [`Theseus.Framework.Algorithm,`Theseus.Framework.AlgorithmCount,
    `Theseus.Framework.AlgorithmRange,`Theseus.Framework.AlgorithmOperators,
    `Theseus.Framework.AlgorithmFrame,`Theseus.Framework.AlgorithmBranch,
    `Theseus.Framework.AlgorithmTraversal,`Theseus.Framework.AlgorithmInvocation,
    `Theseus.Framework.AlgorithmTemplate,`CountSelection,`CountRuns,`CountExpressions,
    `CountControls,`CountPositions] [] [``CountControls.abi,``CountControls.wrongPosition,
      ``CountPositions.original,``CountPositions.missing,``CountPositions.moved,
      ``CountPositions.wrongLiteral,``CountPositions.wrongOperator,``CountExpressions.bindings,
      ``CountRuns.witness,``CountControls.comparison,``CountControls.wrongField,
      ``CountControls.conversion,``CountControls.effect,``CountControls.capture,
      ``CountControls.wrongOverload,``CountControls.missingOperand,``CountControls.missingOrder,
      ``CountControls.changedOperator,``CountControls.wrongCharge,``CountControls.overflow]

end Theseus.Tests.CountAudit
