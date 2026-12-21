import tests.framework.lowering.EntryControls
import tests.framework.lowering.EntryDirect
import tests.framework.AuditModules

namespace Theseus.Tests.Lowering
open Lean Framework Framework.Lower

#print axioms Entry.progress
#print axioms Entry.failed
#print axioms EntryCases.sumRun
#print axioms EntryCases.findRun
#print axioms EntryCases.lateFault

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let forbid := [`Theseus.Frontend,`Theseus.Machine]
  let target := [``Fn.emit,``Config.image,``Cmd.code,``Step,``Stmt,``Theseus.invoke,``bindParam,
    ``enterFunction,``Memory.bind,``program,``Entry.image,``Entry.call]
  -- The loop action reserveLocal shares the store allocator. The
  -- independently specified parameter action builds its own block.
  checkPass env [``Entry.prepare] (``Memory.reserve :: target ++ forbid)
    [``Entry.fresh,``Entry.aliasStore,``Memory.element]
  checkModules env [`tests.framework.lowering.EntryStart] (target ++ forbid)
    [``Entry.prepare,``Entry.fresh,``Entry.aliasStore,``Memory.element,``Entry.progress,
     ``Entry.failed,``Entry.first,``Fn.entry,``Prefix]
  let sim := [``Entry.simulate,``Entry.binding,``Entry.dispatch,``Step.invoke,``Entry.prepare,
    ``Prefix.simulate,``Move.matches,``Theseus.invoke,``enterFunction,``bindParam,``Memory.bind]
  let roots := [``sumResult,``findResult,``sumTrace,``findTrace,``normal_path,``snapshot,
    ``faultReached,``Controls.actualSteps,``Controls.naiveSteps]
  let direct := [`Theseus.Tests.Lowering.EntryDirect,`Theseus.Tests.Lowering.Direct]
  let selected := [`Theseus.Tests.Lowering.EntryChecked,``sumOK,``findOK,
    ``Certificate,``Algorithm.Checked]
  let readers := [``Certificate.selected,``selectionRead,``loweringRead,
    ``program_declarations,``Algorithm.Checked,``Binding.Holds]
  for (r,bad,req) in [
      (``EntryDirect.sumFromCall,``Direct.findBody,``Direct.sumBody),
      (``EntryDirect.findFromCall,``Direct.sumBody,``Direct.findBody)] do
    checkPass env [r] (bad :: selected ++ roots ++ forbid) (req :: sim)
  for (r,bad,req) in [
      (``EntryChecked.sumFromCall,``findOK,``sumOK),
      (``EntryChecked.findFromCall,``sumOK,``findOK)] do
    checkPass env [r] (bad :: direct ++ roots ++ forbid) (req :: sim ++ readers)
  let sumPath := [``EntryChecked.sumFromCall,``ExitSites.sumPassage,``EntryCases.installedSum]
  let findPath := [``EntryChecked.findFromCall,``ExitSites.findPassage,``EntryCases.installedFind]
  let common := [``continue_once,``return_skips,``travel_path,``Entry.extend] ++ sim ++ readers
  checkPass env [``EntryCases.sumRun] (findPath ++ direct ++ roots ++ forbid) (sumPath ++ common)
  checkPass env [``EntryCases.findRun] (sumPath ++ direct ++ roots ++ forbid) (findPath ++ common)
  checkPass env [``EntryCases.lateFault] (sumPath ++ direct ++ roots ++ forbid)
    ([``typedFault,``EntryChecked.findFromCall] ++ sim ++ readers)
  checkModules env [`tests.framework.lowering.EntryProof,`tests.framework.lowering.EntryChecked,
      `tests.framework.lowering.EntryDirect,`tests.framework.lowering.EntryCases,
      `tests.framework.lowering.EntryControls] (roots ++ forbid)
    ([``Entry.safe,``Entry.partialPost,``EntryChecked.noRoom,``EntryChecked.nullReference,
      ``EntryCases.referent,``EntryCases.fieldSurvives,``EntryControls.wrongKinds,
      ``EntryControls.nullStops,``EntryControls.hiddenNull,``EntryControls.pastEnd,
      ``EntryControls.noCopy,``EntryControls.noSkippedSlot] ++ common)
  logInfo "checked six modules including independent binding, two call paths and a field fault"

run_meta do
  for (direct,certified) in [(``EntryDirect.sumFromCall,``EntryChecked.sumFromCall),
      (``EntryDirect.findFromCall,``EntryChecked.findFromCall)] do
    unless ← Meta.isDefEq (← getConstInfo direct).type (← getConstInfo certified).type do
      throwError "changed endpoint {direct} {certified}"
    logInfo m!"matched {direct} with {certified}"
  if ← Meta.isDefEq (← getConstInfo ``EntryDirect.findFromCall).type
      (← getConstInfo ``EntryChecked.sumFromCall).type then
    throwError "accepted mismatched parameter forms"

end Theseus.Tests.Lowering
