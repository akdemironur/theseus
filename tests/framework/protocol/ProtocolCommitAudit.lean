import ProtocolCommitRecords
import ProtocolLiveCuts
import tests.framework.AuditModules

/-! Check the decoder independently of reachable histories. The lower
    bound needs nine physical prefixes and cannot use the decoder proof. -/
namespace ProtocolCheck
open Lean Theseus Tests Framework Library Library.Concurrent
open Theseus.Framework.Protocol Commits

set_option maxHeartbeats 26000000
set_option maxRecDepth 16384

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let forbidden := [`ProtocolCheck.Reached,`ProtocolCheck.Controls,`ProtocolCheck.Examples,
    `Theseus.Library.Concurrent.FIFO.Witness,`Theseus.Library.Concurrent.Cell.Witness,
    `Theseus.Applications.Protected.Witness,``Theseus.initial_sound,``Theseus.run,
    `Theseus.Library.Concurrent.Scheduler]
  let cell := [``Scalar.plan,``Scalar.client,``Scalar.method,``Applications.Protected.implementation]
  let queue := [``QueueCheck.plan,``QueueCheck.client,``QueueCheck.method,``Applications.Bounded.certified]
  let application := [``Compressed.read,``Delivery.read_iff,``Delivery.Queue.result_iff,
    ``Cell.program,``FIFO.parallel] ++ cell ++ queue
  let generic := [``effect,``Commits.project,``reconstruct,``track,``agree,``Commits.step]
  let linked := [``CommitLink.joined,``Commits.finish_iff,``serial,``full_iff,``quota,``bits,``terminal,
    ``Path.raceFree,``Resources.combine,``Tick.join,``Tick.unlock,``Tick.instruction] ++ generic
  checkModules env [`ProtocolCommits,`ProtocolLive] (forbidden ++ application)
    (generic ++ [``determinate,``price,``serial,``Commits.finish_iff,``live_agreement,``localExact])
  checkPass env [``live] (forbidden ++ application ++ [``terminal,``completed,``Commits.finish_iff])
    [``liveStep,``Commits.project,``effect,``recover_view,``localExact,``restore,``stage,``cursor]
  checkPass env [``CommitLink.cell] (forbidden ++ queue) (linked ++ cell ++ [``Delivery.scalar])
  checkPass env [``CommitLink.queue] (forbidden ++ cell) (linked ++ queue ++ [``Delivery.Queue.result_iff])
  checkPass env [``CommitLink.pairRecords] forbidden (cell ++ queue ++
    [``CommitLink.report,``CommitLink.fields,``Commits.finish_iff,``total,``bits,
      ``Compressed.cellRead,``Compressed.fifoRead,``Delivery.scalar,``Delivery.Queue.result_iff])
  checkPass env [``CommitLink.lastBit] (forbidden ++ cell ++ [``Delivery.Cases.zero,``Delivery.Cases.one])
    (linked ++ queue ++ [``CommitLink.byLast,``CommitLink.queue,``CommitLink.queuePath])
  checkPass env [``LiveCuts.enough] (forbidden ++ cell ++ [``LiveCuts.necessary,``LiveCuts.nine])
    (queue ++ [``LiveCuts.sufficient,``live,``Delivery.read_iff,``Compressed.exactRead])
  checkPass env [``LiveCuts.necessary]
    (forbidden ++ cell ++ [``LiveCuts.enough,``LiveCuts.sufficient,
      ``Commits.observe,``restore,``live,``CommitLink.byLast])
    (queue ++ [``LiveCuts.nine,``LiveCuts.identify,``Delivery.read_iff,``Tick.instruction,``Tick.unlock])
  checkModules env [`ProtocolCommitRecords,`ProtocolCommitLink,`ProtocolCommitCases,`ProtocolLiveCuts]
    forbidden [``CommitLink.reordered,``CommitLink.pendingReal,``CommitLink.oversubscribed,
      ``CommitLink.queuePath,``CommitLink.pairRecords,``LiveCuts.sufficient,``LiveCuts.necessary]

end ProtocolCheck
