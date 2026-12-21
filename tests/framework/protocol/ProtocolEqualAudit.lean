import ProtocolEqualLink
import tests.framework.AuditParts

namespace ProtocolCheck.Equal
open Lean Theseus Tests Framework Library Library.Concurrent

set_option maxHeartbeats 8000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let schedules := [`Theseus.Library.Concurrent.FIFO.Witness, `ProtocolCheck.Reached,
    `ProtocolCheck.Examples]
  checkPass env [``Protocol.distinctReturns] (schedules ++ [`ProtocolCheck])
    [``Protocol.eventAt, ``Protocol.returned, ``Protocol.prefixLaw, ``Protocol.Grows.saved]
  let essential := [``QueueCheck.plan, ``QueueCheck.client, ``Applications.Bounded.certified,
    ``Protocol.distinctReturns, ``Protocol.Plan.all, ``Protocol.Plan.step]
  checkPass env [``keys] schedules essential
  checkPass env [``duplicate] schedules (``keys :: essential)
  checkPass env [``reusedKey] (``twoPushes :: schedules) (``duplicate :: essential)
  checkPass env [``twoPushes] [``FIFO.Witness.zero, ``FIFO.Witness.delayed, `ProtocolCheck.Reached]
    ([``FIFO.Witness.one, ``Paths.queue, ``keys] ++ essential)
  checkParts env [`Theseus.Framework.ProtocolReturns, `ProtocolEqual, `ProtocolEqualLink]
    [] [``reusedKey, ``twoPushes]

end ProtocolCheck.Equal
