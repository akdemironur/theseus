import Direct
import Shared
import SharedLoops

/-! Compare the statement expressions in the kernel environment. Each
root must also pass the transitive assumption and dependency traversal. -/
open Lean Theseus.Tests
set_option maxHeartbeats 10000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let pairs := [
    (``JointSearch.directHit, ``JointSearch.sharedHit),
    (``JointDrain.directRemoval, ``JointDrain.sharedRemoval),
    (``JointPartial.Witness.directWalk, ``JointPartial.Witness.sharedWalk),
    (``LinkedShift.advance, ``Shared.mappedA),
    (``LinkedShift.destroy, ``Shared.mappedB),
    (``Direct.A.missCase, ``Shared.A.missCase),
    (``Direct.B.dispatch, ``Shared.B.dispatch),
    (``Direct.B.teardown, ``Shared.B.teardown),
    (``Direct.B.rejectReplay, ``Shared.B.rejectMatches),
    (``Direct.rejectMap, ``Shared.rejectMap)]
  for (left,right) in pairs do
    let .thmInfo x ← getConstInfo left | throwError "expected theorem {left}"
    let .thmInfo y ← getConstInfo right | throwError "expected theorem {right}"
    unless x.type == y.type do throwError "different targets at {left} and {right}"
    logInfo m!"compared {left} with {right}"
  checkPass env (pairs.map Prod.fst)
    (`Theseus.Framework.Dependencies :: `Shared :: pairs.map Prod.snd)
    [``JointSearch.stopNonempty,``JointPartial.Witness.paidStop,``ShiftTest.mapA,``ShiftTest.mapB,
     ``OwnerReset.Replay.parent,``OwnerReset.Replay.deletedBody,``Count.Readable.compare]
  checkPass env (pairs.map Prod.snd) (`Direct :: pairs.map Prod.fst)
    [``Shared.sourceA,``Shared.sourceB,``Shared.B.reads,``Shared.A.reads,
     ``Theseus.Framework.Dependencies.Fact.charge,``Theseus.Framework.Dependencies.Fact.ownership,
     ``Theseus.Framework.Dependencies.Fact.stopped]
