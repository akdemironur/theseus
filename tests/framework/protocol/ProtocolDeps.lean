import tests.framework.KernelDeps
import ProtocolWitness
import ProtocolControls
import ProtocolPaths
import ProtocolCompare

namespace ProtocolCheck.Audit
open Lean Theseus Tests Framework Library Library.Concurrent

set_option maxHeartbeats 10000000
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``FIFO.Witness.one,``FIFO.Witness.zero,``FIFO.Witness.delayed,
    ``Applications.Protected.Witness.reaches,``Applications.Protected.Witness.blocked,
    ``Examples.reverseReplies,``initial_sound]
  let provider := [``Applications.Protected.implementation,``Applications.Bounded.certified]
  let generated := [``Protocol.Counters.infer,``Protocol.Counters.Law.sound,
    ``Protocol.Counters.inventory,``Protocol.Counters.generated]
  let steps := [``Protocol.Plan.wp,``Protocol.Plan.run,``Protocol.Plan.step,
    ``Protocol.lock,``Protocol.instruction,``Protocol.unlock,``Protocol.localChange,
    ``Resources.split,``Resources.combine,``Protocol.issue,``Protocol.agree,``Protocol.track,
    ``Protocol.bill_commit,``Model.room.charge,``Path.raceFree] ++ generated
  checkPass env [``Scalar.client,``QueueCheck.client] (provider ++ blocked)
    [``Scalar.method,``QueueCheck.method,``Queue.CertifiedSpec,``Cell.Spec,``FIFO.pop_observe]
  checkPass env [``Scalar.all] (``Verified.wp :: blocked)
    (``Applications.Protected.implementation :: ``Scalar.client :: steps)
  checkPass env [``QueueCheck.plan] blocked [``Applications.Bounded.certified,``QueueCheck.client]
  checkPass env [``Paths.queue] (``Verified.wp :: blocked)
    (``Protocol.balance :: ``Applications.Bounded.certified :: ``QueueCheck.client :: steps)
  checkPass env [``Scalar.complete,``QueueCheck.complete,``QueueCheck.all] blocked
    [``Applications.Protected.afterJoins,``Applications.Bounded.clean,``Applications.Bounded.linearizable]
  checkPass env [``Paths.suffix,``Controls.noDuplicate,``Protocol.extend] blocked
    [``Protocol.eventAt,``Protocol.Extension.append,``Protocol.Extension.split,
      ``Protocol.prefixLaw,``Protocol.Extension.grows,``Protocol.records,``Protocol.Correct.grows]
  checkPass env [``Compare.explicit] generated [``Trace.rec]
  checkPass env [``Compare.generated] [``Compare.explicit] generated
  checkPass env [``Reached.outcomes,``Reached.reversedOnMachine,``Reached.scalar,``Reached.holding] [] blocked.dropLast
  checkPass env [``Controls.otherLocked,``Controls.noSplice,``Controls.wrongOutput,
    ``Controls.preserveOuter,``Controls.wrongBoundary,``Controls.wrongAnswer,``Controls.noCreditedWait,
    ``Controls.noLostFailure,``Controls.noReturnCharge,``Controls.startsAtZero,
    ``Controls.noOldPayload,``Examples.identities,``Examples.pendingResponses] []
    [``FIFO.pop_observe,``Resources.combine,``Examples.reverseReplies]

end ProtocolCheck.Audit
