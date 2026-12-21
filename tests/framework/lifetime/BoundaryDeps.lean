import tests.framework.KernelDeps
import BoundaryControls

/-! Follow checked declarations to keep interpreter witnesses out of
    universal proofs and require actual schedule replay in the provider. -/
namespace BoundaryReplay.Audit
open Lean Theseus Tests Framework Framework.LifetimeBoundary
open Applications.Stop Applications.Restoration

set_option maxHeartbeats 5000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let forbidden := [``strictReached,``gateReached,``permittedReached,``declinedReached,
    ``onThrow,``onReturn,``initial_sound,``RollbackTrace.record_sound]
  let need := [``Check.raise,``Process.leave,``Unwinding.replay,``Plan.drain,``Check.path]
  checkPass env [``strictVerified] forbidden (``strict :: need)
  checkPass env [``permittedVerified] forbidden (``permitted :: ``Boundary.Returned.done :: need)
  checkPass env [``gateVerified] forbidden (``gate :: ``Failure.Aborted.mk :: need)
  checkPass env [``declinedVerified] forbidden (``declined :: ``Process.abort :: need)
  checkPass env [``Recovery.provider] (``Header.operation :: forbidden)
    [``Recovery.clean,``Recovery.schedule,``Recovery.first,``Recovery.second,``Plan.replay,
      ``Header.guardDispose,``Header.build,``Logic.Guard.consume_guard]
  checkPass env [``Recovery.observed] forbidden
    [``Recovery.provider,``Applications.Restoration.checked,``Resumption.Prove.observed]
  checkPass env [``Controls.recoveredExact] []
    [``Recovery.observed,``onThrow,``onReturn]

end BoundaryReplay.Audit
