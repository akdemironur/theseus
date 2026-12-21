import AuxiliaryControls

namespace Theseus.Tests.AuxiliaryAudit
open Lean Framework.Auxiliary

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkParts env [`Theseus.Framework.Auxiliary,`Theseus.Framework.AuxiliaryMode]
    [`Theseus.Tests] [``enumerate,``normalize,``replay]
  checkParts env [`AuxiliaryCases,`AuxiliaryReverse,`AuxiliaryChecksum,`AuxiliaryControls]
    [`Theseus.Framework.Auxiliary] [``AuxiliaryControls.unlicensedTarget,
      ``AuxiliaryControls.wrongOrder,``AuxiliaryCases.generated,``AuxiliaryChecksum.sharedChild,
      ``AuxiliaryReverse.client,``AuxiliaryChecksum.client]

end Theseus.Tests.AuxiliaryAudit
