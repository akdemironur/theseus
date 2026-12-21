import tests.framework.plan.NormalizeAudit
import tests.framework.AuditModules

namespace Theseus.Tests.Normalization
open Lean Framework.Normalize

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let engine := [``prepare,``validate]
  let env ← getEnv
  checkModules env [`Theseus.Framework.NormalizeMeasure,
      `tests.framework.plan.NormalizeBorrow,`tests.framework.plan.NormalizeControls,
      `tests.framework.plan.NormalizeScan] engine
    [``recoverAfterChildren,``Measure.sound,``NormalizeScan.scan,``Borrow.prefixStore]
  checkModules env [`Theseus.Framework.Normalize] [] engine

end Theseus.Tests.Normalization
