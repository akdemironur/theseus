import PhysicalReject
import tests.framework.KernelDeps
import tests.framework.PhysicalCalls

/-! The original calls are type references only. Inspect the three actual
proofs independently, including opaque dependencies and constructors. -/
namespace Theseus.Tests.PhysicalScan
open Lean Framework Framework.Physical Remove

private def readProof (env : Environment) (name : Name) : CoreM TheoremVal := do
  let some (.thmInfo th) := env.checked.get.find? name | throwError "missing theorem {name}"
  pure th

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let common := [``invoke,``count,``walk,``advance,``account,``While.account,
    ``Physical.Checked.advance,``Physical.Checked.stop,``Table.Matches.balance,``Table.Matches.stop,
    ``Accumulated.extend,``Edits.frame,``PhysicalSearch.verified,``PhysicalSearch.move,
    ``JointLoop.Model.Prefix.advance,``JointLoop.Model.Laws.cleanup,
    ``JointSearch.leave,``Library.Search.tests_seek,
    ``Templates.Facts.step,``Templates.Facts.read,``assemble,``inferCap]
  let banned := [``JointSearch.invoke,``JointSearch.inferred,``Physical.Checked.walk,``Physical.Checked.rule,
    ``JointLoop.Model.Laws.atTest,``JointLoop.Model.Laws.rule,``JointLoop.Model.Laws.traversal,
    ``JointLoop.Model.Joint.descent,`WhileSearch.scan,``Templates.inferred,``Templates.direct]
  let rank := [``inferDrop,``choose]
  let fields := [``inferFields,``rates,``fees]
  let direct := [``fieldsStart,``fieldsNext]
  for (name,needed,absent) in [
      (``generated,rank ++ fields,``manualDrop :: direct),
      (``manualRank,``manualDrop :: fields,rank ++ direct),
      (``manualFields,rank ++ direct,``manualDrop :: fields)] do
    let proof ← readProof env name
    for prior in [``JointSearch.invoke,``JointSearch.inferred] do
      unless Kernel.isDefEqGuarded env {} proof.type (← readProof env prior).type do
        throwError "{name} has a different type from {prior}"
    unless proof.value.eta.isAppOf ``invoke && proof.value.eta.appArg!.isAppOf ``assemble do
      throwError "wrong assembly at {name}"
    checkPass env [name] (banned ++ absent) (common ++ needed)
  checkPass env [``count] [``JointSearch.agrees,``JointLoop.Model.Cleanup.count]
    [``Report.progress,``Report.paid,``Library.Search.tests_seek]
  checkPass env [``rejected] banned [``altered,``PhysicalSearch.costs,``Table.Matches.cost]
  checkPass env [``wrongFinal] banned [``Report.last,``Report.total,``Report.progress]

end Theseus.Tests.PhysicalScan
