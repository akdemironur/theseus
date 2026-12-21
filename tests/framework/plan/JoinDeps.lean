import tests.framework.KernelDeps
import JoinOwnerWitness
import JoinIteratorLink
import JoinOwnerCompare
import JoinIteratorCompare
import JoinControls

namespace JoinCheck
open Lean Theseus Tests Framework Framework.Automatic

set_option maxHeartbeats 9000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``GateJoin.witness,``GateJoin.disposal,``initial_sound]
  let joined := [``Join.bind,``Join.Edge.inject]
  checkPass env [``GateJoin.client] ([``Applications.Owner.implementation,``GateJoin.direct] ++ blocked)
    ([``GateJoin.gate,``GateJoin.observe,``GateJoin.tail,``Join.fork,
      ``Logic.wp_next,``Right.short,``Right.more,``Run.inner,``Applications.Owning.get] ++ joined)
  checkPass env [``GateJoin.verified] blocked [``GateJoin.client,``Applications.Owner.implementation]
  checkPass env [``IteratorJoin.joined] [``Library.Mini.implementation,``Library.Mini.concrete,``initial_sound]
    ([``IteratorJoin.grown,``IteratorJoin.kept,``IteratorJoin.invoke,``IteratorJoin.readSize,``Join.split,
      ``Library.Mini.Caller.Observation.size,``Logic.Indexed.wp_call2] ++ joined)
  checkPass env [``IteratorJoin.linked] [``initial_sound]
    [``IteratorJoin.joined,``Library.Mini.implementation,``Library.Mini.linked]

  checkPass env [``IteratorJoin.linkedSaved] [``initial_sound]
    [``IteratorJoin.withSaved,``IteratorJoin.joined,``Logic.Indexed.Rule.frame,
     ``IteratorJoin.Observed.sameSlot,``IteratorJoin.Observed.preserved,``IteratorJoin.Observed.noDereference]
  checkPass env [``GateJoin.named] (``GateJoin.client :: joined)
    [``GateJoin.namedGate,``GateJoin.namedTail,``Automatic.Expression.binary]
  checkPass env [``GateJoin.normalized,``GateJoin.direct] (``GateJoin.namedGate :: joined)
    [``Automatic.Expression.gate,``Automatic.Expression.binary]
  checkPass env [``IteratorJoin.named] joined
    [``IteratorJoin.readSize,``IteratorJoin.kept,``IteratorJoin.grown]
  checkPass env [``IteratorJoin.direct] (``IteratorJoin.readSize :: joined)
    [``Library.Mini.Caller.Observation.size,``IteratorJoin.kept,``IteratorJoin.grown]
  checkPass env [``IteratorJoin.framed,``GateJoin.missingOrder,``GateJoin.noChargedSkip,
    ``IteratorJoin.handlerMismatch,``IteratorJoin.noStaleWord,``IteratorJoin.Observed.noLostAlternative,
    ``IteratorJoin.Observed.noSilentPublication,``IteratorJoin.Observed.wrongIndex] blocked
    [``IteratorJoin.joined]

end JoinCheck
