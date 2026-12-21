import AuxiliaryTreeCheck
import AuxiliaryTreeAudit
import tests.framework.AuditParts

namespace Theseus.Tests.TreeCellsAudit
open Lean Framework TreeCells

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let law := ``AuxiliaryTree.concat
  let old := [``AuxiliaryTree.pop,``AuxiliaryTree.metric,``AuxiliaryTree.agenda,
    ``AuxiliaryTree.implementation,``AuxiliaryTree.verified,``AuxiliaryTree.linked,
    ``TreeBody.implementWith,``TreeBody.optIn,``TreeBody.implementation,
    ``Tree.explicit,``Tree.automatic,``Tree.inferred,``Tree.measured,``Tree.Measure.stop,
    ``Buffer.Runs.loop,``Buffer.Runs.annotate,`Theseus.Tests.TreeLink,`Theseus.Tests.TreeWitness,
    `Theseus.Tests.AuxiliaryTreeControls,`Theseus.Library.Execution,`Theseus.Framework.Auxiliary,
    `Theseus.initial_sound,`Lean.ofReduceBool,`Lean.ofReduceNat,`Lean.trustCompiler]
  let model := [law,``AuxiliaryTree.emitVisits,``Tree.Shape.rec,``List.append_assoc]
  let cover := [``TreeCells.permutation,``List.perm_append_comm,``List.range'_append_1,
    ``Trail.order,``Trail.exactly,``Trail.once,``List.nodup_range']
  let memory := [``TreeBody.selected,``TreeBody.scan,``TreeCells.step,``TreeCells.advance,
    ``loads,``Both.first,``Both.second,``Access.read,``firstRead,``secondRead,``Buffer.Read.atIndex,
    ``Buffer.Runs.write,``Logic.Indexed.slice.update,``Logic.Indexed.eval_subscript,
    ``Tree.Valid.visit,``Tree.remove,``Tree.insert,``Tree.Located.read]
  let scan := [``Tree.Valid.skip,``TreeCells.progress,``TreeCells.guard,``Loaded.length,
    ``Reads.step,``Trail.sweep,``Trail.census,``Logic.To.choose,
    ``Logic.Exec.skip,``Buffer.Holds.values]
  let body := [``TreeCells.implement,``existsTrail,``report,``Tree.finish,``Buffer.implement,
    ``Buffer.invoke,``Buffer.leave]
  let client := [``TreeCaller.caller,``TreeCells.linked,``Buffer.Caller.ClientPlan.call,
    ``Buffer.Caller.cleanup,``Logic.Indexed.retire_array]
  for (fresh, prior) in [(``TreeCells.implement,``TreeBody.implementation),
      (``TreeCells.verified,``AuxiliaryTree.verified)] do
    unless Kernel.isDefEqGuarded env {} (← getConstInfo fresh).type (← getConstInfo prior).type do
      throwError "different public judgment {fresh}"
  for use in [``TreeCells.permutation,``Trail.order] do
    let .thmInfo proof ← getConstInfo use | throwError "missing proof {use}"
    unless proof.value.getUsedConstants.contains law do
      throwError "{use} does not apply the checked law directly"
    logInfo m!"{use} uses {law} directly"
  checkPass env [``TreeCells.permutation] (old ++ [``Trail.order]) [law,``List.perm_append_comm]
  checkPass env [``Trail.order] (old ++ [``TreeCells.permutation]) [law]
  checkPass env [``TreeCells.advance] (law :: old) memory
  checkPass env [``rejectLoads] old [``Reads.trail,``TreeCells.duplicate,``swapped,``nullCase]
  checkPass env [``Trail.census] old (cover ++ scan ++ memory ++ model)
  checkPass env [``TreeCells.implement] (`Theseus.Tests.TreeCaller :: old)
    (cover ++ scan ++ memory ++ model ++ body)
  checkPass env [``TreeCells.verified] old (client ++ cover ++ scan ++ memory ++ body)
  checkPass env [``AuxiliaryTree.verified] [`Theseus.Tests.TreeCells]
    [law,``AuxiliaryTree.pop,``AuxiliaryTree.metric,``TreeBody.implementWith]
  checkParts env [`AuxiliaryTreeCells,`AuxiliaryTreeRead,`AuxiliaryTreeStep,`AuxiliaryTreeSweep,
    `AuxiliaryTreeCheck] old [``TreeCells.verified,``exampleTrace,``TreeCells.sites,
      ``TreeCells.duplicate,``swapped,``nullCase,``Reads.trail,``rejectLoads]
end Theseus.Tests.TreeCellsAudit
