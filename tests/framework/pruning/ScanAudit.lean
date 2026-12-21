import PruneAudit
import TrialScan
import TrialImplementationAt
import TrialSeekResults
import TrialOriginalLink

open Lean Theseus Theseus.Tests Theseus.Applications

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let bans := [``run,``initial_sound,`Theseus.Library.Execution,`Theseus.Library.Search.generic,
    `Theseus.Library.Search.implementation,`Theseus.Library.Search.verifiedCursor]
  let scan := [``Framework.VC.Plan.run,``Framework.While.account,``Step,``Framework.Definition.position,
    ``Library.Search.library,``Framework.Guard.inBlock,``Seek.Operations.inspect,
    ``Seek.Operations.increment,``Seek.Operations.stop,``Seek.Operations.leave]
  checkPass env [``WhileSearch.scan]
    (bans ++ [``Seek.Operations.next,``Seek.Operations.traverse,``Seek.genericAt]) scan
  checkPass env [``Seek.implementationAt,``SeekClient.verifiedPointer,``SeekClient.verifiedCursor,
      ``SeekClient.verifiedGuarded,``SeekClient.comparePointer,``SeekClient.compareCursor]
    (bans ++ [``WhileSearch.scan]) [``Seek.Operations.traverse,``Seek.Operations.next,``Seek.genericAt,
      ``Seek.implementation,``SeekClient.pointerCaller,``SeekClient.cursorCaller,``SeekClient.guardedCaller]
  checkPass env [``SeekClient.witnessPointer,``SeekClient.witnessCursor,``SeekClient.witnessGuarded]
    [``Seek.genericAt,``WhileSearch.scan] [``Library.Execution.witness]
  checkPass env [``SeekClient.exactPointer,``SeekClient.exactCursor,``SeekClient.exactGuarded,
      ``SeekClient.reject_late,``SeekClient.reject_outside,``SeekClient.reject_early] []
    [``Logic.VerifiedMain.only,``SeekClient.verifiedCursor,``SeekClient.witnessCursor]
  PruneAudit.record env
