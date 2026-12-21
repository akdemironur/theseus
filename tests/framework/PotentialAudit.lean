import tests.framework.KernelDeps
import PotentialBounds

namespace Theseus.Tests.MiniPotential
open Lean Framework.Potential Library Library.Mini
set_option maxHeartbeats 6000000

#print axioms found
#print axioms Path.telescope
#print axioms selected
#print axioms manual
#print axioms automatic
#print axioms growRule
#print axioms pushRule
#print axioms reserveRule
#print axioms moveRule
#print axioms destroyRule
#print axioms client
#print axioms accounting
#print axioms underpaid
#print axioms spliced
#print axioms clipped

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let noRun := [``client,``witness,``clientVerified,``Caller.complete]
  checkPass env [``manual] (noRun ++ [``automatic,``enumerated,``search]) [``explicit]
  checkPass env [``automatic] (noRun ++ [``manual,``coefficients,``sample])
    [``enumerated,``found,``selected,``search,``explicit]
  checkPass env [``least] (noRun ++ [``manual,``sample]) [``automatic,``necessary]
  checkPass env [``accounting] noRun [``sequence,``automatic,``Path.telescope,``input]
  checkPass env [``client] [] [``program,``clientEntry,``Caller.complete,``clientVerified,
    ``witness,``sequence,``implementation]
  checkPass env [``underpaid] noRun [``unchanged]
  checkPass env [``spliced] noRun [``Path.tail,``Path.starts,``enumerated]

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let fromRule := fun (rule impl projection : Name) =>
    checkPass env [rule]
      [``client,``sample,``manual,``accounting,``clientVerified,``witness,``Caller.complete]
      [impl,projection,``program,``linked,``attach,``automatic,``Measured,``Logic.Indexed.Rule]
  fromRule ``growRule ``Grow.implementation ``measureCopy
  fromRule ``pushRule ``Push.implementation ``measurePush
  fromRule ``reserveRule ``Reserve.implementation ``measureReserve
  fromRule ``moveRule ``Relocate.implementation ``measureMove
  fromRule ``destroyRule ``destructor ``measureDestroy

end Theseus.Tests.MiniPotential
