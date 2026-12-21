import ProtocolFrameLink
import tests.framework.AuditModules

/-! Check each direction separately. In particular the impossible
    reconstructions must use the same plan and reachable observation as
    the positive proofs, without using a supplied complete scheduler run. -/
namespace ProtocolCheck.Frame
open Lean Theseus Tests Framework Library Library.Concurrent Logic Logic.Indexed

set_option maxHeartbeats 18000000
set_option maxRecDepth 16384

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let witness := [`ProtocolCheck.Reached,`ProtocolCheck.Controls,`ProtocolCheck.Examples,
    `Theseus.Library.Concurrent.FIFO.Witness,`Theseus.Library.Concurrent.Cell.Witness,
    `Theseus.Applications.Protected.Witness,``Theseus.initial_sound,`Theseus.run,
    `Theseus.Library.Concurrent.Scheduler]
  let concrete := [``Scalar.plan,``QueueCheck.plan,``Applications.Protected.implementation,
    ``Applications.Bounded.certified]
  let common := [``First.prepare,``First.running,``follow,``Logic.live_progress,
    ``Tick.unlock,``Tick.instruction,``Tick.lock,``Tick.call,``Resources.split,
    ``Protocol.issue,``Protocol.bill_commit,``Model.room.charge,``Protocol.Priced]
  let positive := [``First.complete,``First.rebuild,``Resources.combine]
  let negative := [``First.reject,``owner_exclusive,``Logic.allocate]
  let scalar := [``Scalar.plan,``Scalar.client,``Scalar.method,``Applications.Protected.implementation,``bump]
  let queue := [``QueueCheck.plan,``QueueCheck.client,``QueueCheck.method,``FIFO.pop_observe,
    ``Applications.Bounded.certified,``pop]
  checkModules env [`ProtocolFrame] (witness ++ concrete) (common ++ positive ++ [``First.reject])
  for (ok,bad,seen,need,other) in [(``cell,``lostCell,``cellReached,scalar,queue),
                                 (``fifo,``lostOutput,``fifoReached,queue,scalar)] do
    checkPass env [ok] (witness ++ other ++ [``First.reject,bad,seen]) (need ++ common ++ positive)
    checkPass env [bad] (witness ++ other ++ [``First.rebuild,``First.complete,ok,seen])
      (need ++ common ++ negative)
    checkPass env [seen] (witness ++ other ++ [``First.reject,bad])
      (need ++ common ++ positive ++ [ok,``obtainReceipt,``Path.raceFree])
  checkPass env [``lostFifo] (witness ++ scalar ++ [``fifo,``fifoReached])
    ([``missing,``retained,``lostOutput] ++ queue ++ negative)
  checkModules env [`ProtocolFrameLink] witness [``cellReached,``fifoReached,``lostCell,``lostOutput,``lostFifo]

#print axioms follow
#print axioms First.running
#print axioms First.prepare
#print axioms First.rebuild
#print axioms First.complete
#print axioms First.reject
#print axioms cell
#print axioms fifo
#print axioms lostCell
#print axioms lostOutput
#print axioms lostFifo
#print axioms obtainReceipt
#print axioms cellReached
#print axioms fifoReached

end ProtocolCheck.Frame
