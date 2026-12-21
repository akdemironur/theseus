import ActiveFrameRead
import tests.framework.AuditModules

namespace Composition.ActiveCut
open Lean Theseus Tests Logic Framework Framework.LifetimeComposition

#print axioms liveBefore
#print axioms liveAfter
#print axioms stack
#print axioms borrow
#print axioms preserves
#print axioms discharge
#print axioms compose
#print axioms handoff
#print axioms verified
#print axioms results
#print axioms histories
#print axioms readBoth
#print axioms stale
#print axioms noLostException
#print axioms checked

set_option maxHeartbeats 7000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let inherited := [`Composition.failedBody,`Composition.Reachable,``Certified,
    `Theseus.RollbackTrace.record,`Theseus.Library.Execution]
  let other := [``nonempty,``entire,``histories,``results]
  let steps := [``handoff,``start_two,``compose,``Fragment.bind,``Action.bind,
    ``writeFrame,``writeInner,``discharge,``suffix,``sibling,``release,``change_point,
    ``preserves,``Fragment.frame,``Action.use,``answer,``caught]
  checkPass env [``verified] (``checked :: inherited ++ other) steps
  checkPass env [``checked] (``verified :: inherited ++ other)
    ([``readBoth,``agreement,``HasInt.load] ++ steps)
  checkPass env [``stale,``noLostException] (steps ++ inherited)
    [``readBoth,``liveAfter,``Retained.slots]
  checkPass env [``results] inherited [``verified,``VerifiedMain.only,``entire,``LifetimeComposition.progress]
  checkModules env [`ActiveFrame,`ActiveFrameMain,`ActiveFrameRead] inherited
    [``verified,``stale,``noLostException,``checked,``results,``histories]

end Composition.ActiveCut
