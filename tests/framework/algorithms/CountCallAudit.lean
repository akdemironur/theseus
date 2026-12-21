import CountCallSelection
import tests.framework.AuditModules

namespace Theseus.Tests.CountCallAudit
open Lean Meta Framework.Algorithm Framework.Algorithm.Count CountCallSelection

/-- Check direct proof uses independently of dependencies in the statement. -/
private def uses (name : Name) (need : List Name) : CoreM Unit := do
  let some value := (← getConstInfo name).value? (allowOpaque := true)
    | throwError "missing value of {name}"
  let direct := value.getUsedConstants
  for dep in need do
    unless direct.contains dep do throwError "{name} missing value reference to {dep}"

run_meta do
  for (now,old) in [(``contract,``CountRuns.contract),(``CountCallSelection.invoke,``CountExpressions.rule)] do
    let x ← getConstInfo now
    let y ← getConstInfo old
    unless x.levelParams == y.levelParams && x.type == y.type && (← isDefEq x.type y.type) do
      throwError "changed endpoint {now} versus {old}"
    logInfo m!"matching endpoint {now} and {old}"
    uses now [``agreement,``decision]
  uses ``agreement [``CountSelection.accepted,``CountSelection.exactSelection,``Checked.selected]
  uses ``CountCallSelection.choose [``CountExpressions.caller,``CountCallSelection.fromBody]
  uses ``CountCallSelection.fromBody [``Framework.Occurrence.Node.atPath,``Framework.select,
    ``Pair.a_declarations,``Framework.Definition.signature]

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let ban := [``CountRuns.contract,``CountRuns.witness,``CountExpressions.rule,
    ``CountExpressions.witness,`Theseus.Tests.CountControls]
  let shared := [``decision,``CountCallSelection.choose,``agreement,``Accepted.implementation,``Operations.traverse]
  checkPass env [``contract] ban (``Accepted.link :: shared)
  checkPass env [``CountCallSelection.invoke] ban ([``CountExpressions.site,``CountExpressions.operands,
    ``CountExpressions.input,``Spec.apply] ++ shared)
  checkPass env [``CountCallSelection.choose] [`Theseus.Tests.CountSelection,``CountExpressions.expression,
    ``CountExpressions.slot,``CountExpressions.site] [``Framework.select,``Pair.a_declarations]
  checkModules env [`CountResolve,`CountCallSelection] ban [``ambiguous,``matching,``crossed,``operandPath]

end Theseus.Tests.CountCallAudit
