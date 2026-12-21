import UniqueWitness
import Theseus.Applications.OwnerLaunch
import tests.framework.KernelDeps

namespace TransferCheck
open Lean Theseus Tests Framework.SpecCheck Library.Unique Applications.Owning.Launch

set_option maxHeartbeats 7000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``moved,``released,``historyA,``witnessA,``run,``initial_sound,`Theseus.Library.Execution]
  checkPass env [``verifiedA] blocked
    [``Applications.Owning.callerA,``Applications.Owner.implementation,``entryA,``programA]
  checkPass env [``missesLeak,``noRoom,``wrongRelease] blocked [``transfer,``unchecked,``events]
  checkPass env [``released,``retainedIsFalse] [``verifiedA,``Applications.Owner.implementation]
    [``moved,``historyA,``events,``entryA,``retained,``transfer,``wrongInventory,``refuted]

end TransferCheck
