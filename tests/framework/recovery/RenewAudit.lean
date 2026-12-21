import RenewControls
import tests.framework.AuditParts

/-! Trace the public and linked proofs, the independent witness and all
    controls through opaque terms, including their generated helpers. -/
namespace Theseus.Tests.Renew
open Lean Framework

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``Examples.placementRetry42,``Examples.failedPlacement,``Examples.placementReadUB,
    ``Examples.referencePlacement_result,``Examples.replacement42,``Examples.exactSet]
  let noWitness := old ++ [``witness,`Theseus.Library.Execution,`Theseus.run,`Theseus.explore]
  let noNative := noWitness ++ [``program,``entered,``direct,``fragment,``composed,
    ``Renewal.renew,``LifetimeComposition.renewal]
  checkParts env [`RenewClient] noNative
    [``client,``Result.walk,``Result.verified,``Contract,``Begin]
  checkParts env [`RenewProgram,`RenewLink] noWitness [``verified]
  let shared := [``program,``selected,``entered,``client,``issue,``retire,``endpoint,
    ``bothOrders,``Logic.Indexed.agreement,``Logic.Batch.retire]
  checkPass env [``directResult]
    (noWitness ++ [``composed,``fragment,``LifetimeComposition.renewal])
    (shared ++ [``direct,``Renewal.renew])
  checkPass env [``composedResult] (noWitness ++ [``direct,``Renewal.renew])
    (shared ++ [``composed,``fragment,``scalarUpdate,``LifetimeComposition.renewal,
      ``LifetimeComposition.Fragment.indexed,``Logic.Indexed.replace])
  checkParts env [`RenewCancel,`RenewFailure,`RenewRecover] noNative [``Failure.verified]
  checkPass env [``Failure.verified] noNative
    [``Examples.placementRetry,``Failure.client,``Failure.first,``Failure.issue,``Cancel.rule,
      ``Cancel.endReserved,``Cancel.cut,``Cancel.scan,``LifetimeComposition.cancel,
      ``Failure.handler,``Failure.toCatch,``Failure.retried,``Failure.released,
      ``Failure.bindCopy,``Failure.restart,``Failure.reclaim,``Logic.Batch.retire]
  checkPass env [``witness] (old ++ [``client,``entered,``Contract,``direct,``composed])
    [``program,``Library.Execution.witness]
  checkPass env [``Failure.noStaleRead] noNative
    [``Failure.badPath,``Failure.caught,``Failure.staleRead,``LifetimeComposition.progress]
  checkParts env [`RenewControls] old
    [``exactResult,``nativeWord,``sameValueNewLifetime,``retiredOwner,``Failure.noRollback,
     ``Failure.retained,``Failure.noStaleRead,``Failure.wrongHistory,``Failure.exactRetry]

end Theseus.Tests.Renew
