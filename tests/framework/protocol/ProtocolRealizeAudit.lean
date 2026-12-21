import ProtocolCases
import ProtocolFrameAudit

/-! Separate the construction from the application plans. Follow the
    definitions backing the history count, both executable links, the
    resource transfers, teardown continuations and impossibility proofs. -/
namespace ProtocolCheck.Delivery
open Lean Theseus Tests Framework Library Library.Concurrent Logic Logic.Indexed
open Theseus.Framework.Protocol Schedule

set_option maxHeartbeats 26000000
set_option maxRecDepth 16384

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let forbidden := [`ProtocolCheck.Reached,`ProtocolCheck.Controls,`ProtocolCheck.Examples,
    `Theseus.Library.Concurrent.FIFO.Witness,`Theseus.Library.Concurrent.Cell.Witness,
    `Theseus.Applications.Protected.Witness,``Theseus.initial_sound,``Theseus.run,
    `Theseus.Library.Concurrent.Scheduler,`ProtocolCheck.Frame.First]
  let physical := [``realize,``launch,``resume,``extendCut,``event,``method,``Frame.follow,
    ``Logic.live_progress,``Tick.call,``Tick.ret,``Tick.lock,``Tick.unlock,``Tick.instruction,
    ``Resources.split,``Resources.combine,``bill_commit,``Model.room.charge,``Priced]
  let finish := [``paid_run,``join,``connect,``total,``Path.raceFree,``Tick.join,
    ``Advance.joined,``Verified.recover,``choosePath,``residual,``Arguments.mainReturn]
  let cell := [``Scalar.plan,``Scalar.client,``Scalar.method,``Applications.Protected.implementation,
    ``Scalar.finish,``Scoped.release,``Scoped.cleanup]
  let queue := [``QueueCheck.plan,``QueueCheck.client,``QueueCheck.method,``Applications.Bounded.certified,
    ``QueueCheck.finish,``FIFO.release,``Setup.cleanup]
  let both := [``distinct,``count,``project,``history_iff,``final_iff,
    ``Shuffle.nodup,``Shuffle.length,``launch_complete_iff,``decode_iff,``conserve]
  checkModules env [`ProtocolQuota,`ProtocolShuffle,`ProtocolEnumeration,`ProtocolDelivery]
    (forbidden ++ cell ++ queue) (physical ++ both ++ [``allowed_iff_path,``decode_iff_path])
  checkPass env [``read_iff] (forbidden ++ cell ++ queue) (physical ++ [``Plan.all,``Compressed.exactRead])
  checkPass env [``scalar] (forbidden ++ queue) (physical ++ finish ++ both ++ cell)
  checkPass env [``Queue.fifo] (forbidden ++ cell) (physical ++ finish ++ both ++ queue)
  checkPass env [``scalar_run] (forbidden ++ queue) (physical ++ finish ++ cell)
  checkPass env [``Queue.result_iff] (forbidden ++ cell) (physical ++ finish ++ queue ++
    [``Queue.fold,``Queue.unique,``FIFO.result])
  for ok in [``Cases.zero,``Cases.one] do
    checkPass env [ok] (forbidden ++ cell) (physical ++ finish ++ queue ++
      [``Queue.fifo_run,``Queue.result_iff,``account])
  checkPass env [``Cases.wrongKey] forbidden [``read_iff,``Cases.left]
  checkPass env [``Cases.wrongResult] forbidden [``Queue.result_iff]
  checkPass env [``Cases.over] forbidden [``allowed_iff_path]
  checkModules env [`ProtocolFinish,`ProtocolRealize,`ProtocolCases] forbidden
    [``Cases.wrongKey,``Cases.wrongResult,``Cases.over,``Cases.one,``Cases.zero]

end ProtocolCheck.Delivery
