import tests.framework.AuditParts
import JoinDeps

namespace JoinCheck
open Lean Theseus Tests Framework

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkParts env [`Theseus.Framework.Join,`JoinGate,`JoinOwner,`JoinIterator,
      `JoinOwnerLink,`JoinOwnerWitness,`JoinIteratorControls,`JoinControls,
      `JoinIteratorCompare,`JoinOwnerCompare,`JoinSaved,`JoinIteratorLink]
    [] [``Join.bind,``Join.Edge.inject,``GateJoin.verified,``GateJoin.witness,
        ``IteratorJoin.linkedSaved,``IteratorJoin.Observed.noDereference]

end JoinCheck
