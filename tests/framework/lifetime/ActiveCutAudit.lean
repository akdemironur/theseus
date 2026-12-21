import ActiveCutControls
import tests.framework.KernelDeps

namespace Composition.ActiveCut
open Lean Theseus Tests Logic Framework Framework.LifetimeComposition Library.Recovery

#print axioms prefixAt.sound
#print axioms queued
#print axioms entered
#print axioms writeInner
#print axioms retained
#print axioms writeFrame
#print axioms returned
#print axioms scanned
#print axioms finished
#print axioms writeOuter
#print axioms sibling
#print axioms release
#print axioms suffix
#print axioms active
#print axioms complete
#print axioms caught
#print axioms answer
#print axioms entire
#print axioms remaining
#print axioms exactRest
#print axioms noSecond
#print axioms nonempty
#print axioms atEntry
#print axioms afterWrite
#print axioms pending
#print axioms between
#print axioms withheld
#print axioms reclaimed
#print axioms wrongHistory
#print axioms earlyRelease
#print axioms escaping

set_option maxHeartbeats 2500000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let previous := [`Composition.failedBody,`Composition.insideInner,`Composition.Reachable,
    `Composition.Controls,``Certified,`Theseus.RollbackTrace.record]
  checkPass env [``entire] previous
    [``body,``queued,``prefixAt.sound,``entered,``writeInner,``returned,``scanned,``finished,
     ``writeOuter,``sibling,``Leaf.explicit,``release,``caught,``Boundary.Returned.receive,
     ``Boundary.Returned.done]
  checkPass env [``writeFrame] (previous ++ [``queued,``sibling,``entire])
    [``body,``writeInner,``Fragment.lift,``Fragment.frame,``write_point]
  checkPass env [``wrongHistory] (previous ++ [``entire])
    [``remaining,``Segment.factor,``LifetimeComposition.progress,``noSecond]
  checkPass env [``atEntry,``afterWrite,``escaping,``earlyRelease,``reclaimed] previous
    [``Refused,``Memory.free,``CoreLife.outgoing,``withheld,``Memory.finish_member_spec,
     ``Memory.ended_inaccessible,``Instr.throwValue,``enterUnwind]

end Composition.ActiveCut
