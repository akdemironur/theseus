import BlocksResults
import BlocksControls
import ScopeControls
import OriginAudit
import CombinedResults
import tests.framework.AuditParts

/-! The specialized lookups and the old client conclusions are available
    only as controls. Compare every boundary and check the actual uses
    of the package map through transport to the unchanged open clients. -/
namespace Blocks.Audit
open Lean Theseus Framework Assembly Tests

set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (fresh,old) in [
      (``advance,``ShiftTest.mapA),(``destroy,``ShiftTest.mapB),
      (``toBA,``LinkedShift.toBA),(``toAB,``LinkedShift.toAB),
      (``step,``Combined.Install.advanceBA),(``release,``Combined.Install.destroyAB),
      (``first,``Combined.Install.completeAB),(``second,``Combined.Install.completeBA),
      (``verifiedAB,``Combined.Install.verifiedAB),(``verifiedBA,``Combined.Install.verifiedBA),
      (``outcomeAB,``Combined.exactAB),(``outcomeBA,``Combined.exactBA),
      (``walkAB,``Combined.walkAB_iff),(``walkBA,``Combined.walkBA_iff),(``same,``Combined.sameWalk)] do
    unless Kernel.isDefEqGuarded env {} (← getConstInfo fresh).type (← getConstInfo old).type do
      throwError "different claim at {fresh} and {old}"
  let direct := [``ShiftTest.mapA,``ShiftTest.mapB,`LinkedShift,``Combined.Install.advanceBA,
    ``Combined.Install.destroyAB,``Combined.Install.completeAB,``Combined.Install.completeBA,
    ``Combined.Install.verifiedAB,``Combined.Install.verifiedBA,``Combined.exactAB,``Combined.exactBA,
    ``Combined.walkAB_iff,``Combined.walkBA_iff,``Combined.sameWalk]
  let blocked := [`Combined.Reachable,``Library.Execution.witness,`Theseus.run] ++ direct
  let app := [``checked,``AssemblyOrigin.origins,``Joined.embeddings,``Embeds.method,
    ``Transport.Shift.Checked.link,``Transport.method,``Combined.verify,``Combined.cross,
    ``Combined.cleanup,``Combined.observe]
  checkPass env [``verifiedAB] (blocked ++ [``second,``advance])
    (app ++ [``first,``release,``toAB,``destroy,``Transported.destroy,``TransportSource.localB,
      ``Combined.Native.clientAB,``Pair.clientAB])
  checkPass env [``verifiedBA] (blocked ++ [``first,``destroy])
    (app ++ [``second,``step,``toBA,``advance,``Transported.advance,``TransportSource.localA,
      ``Combined.Native.clientBA,``Pair.clientBA])
  checkParts env [`Theseus.Framework.AssemblyScope,`Theseus.Framework.Assembly,
      `ScopePair,`ScopeControls,`Origin,`OriginAudit,`Blocks,`BlocksControls] (blocked ++ [`Transported])
    [``Scope.checked,``Assembly.slot_injective,``Joined.separate,``injective,``total,``noMain,
     ``Controls.missingDelete,``Controls.wrongArgument,``Controls.overlap,``Controls.falseOrder]
  checkParts env [`BlocksInstall] blocked [``first,``second]
  checkParts env [`BlocksResults] direct [``outcomeAB,``outcomeBA,``same,``Combined.Reachable.walkAB,
    ``Combined.Reachable.walkBA,``Combined.Reachable.ab,``Combined.Reachable.ba]

end Blocks.Audit
