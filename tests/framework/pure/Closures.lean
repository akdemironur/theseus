import tests.framework.AuditModules
import tests.framework.pure.Audit
import tests.framework.pure.SaturateAudit

namespace Theseus.Tests.PureSites.Closures
open Lean Framework.Pure Framework.Saturate

set_option maxHeartbeats 6000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let producers := [`Theseus.Framework.Pure.Hints,`Theseus.Framework.Saturate.Graph]
  checkModules env [`Theseus.Framework.Pure,`Theseus.Framework.Saturate]
    (producers ++ [`Theseus.Tests]) [``Linear.replay,``Modular.replay,``Proof.replay]
  checkModules env [`tests.framework.pure.Sites,`tests.framework.pure.Native,
      `tests.framework.pure.Replay,`tests.framework.pure.Certified,`tests.framework.pure.Controls,
      `tests.framework.pure.SaturateSites,`tests.framework.pure.SaturateDirected,
      `tests.framework.pure.SaturateReplay,`tests.framework.pure.SaturateControls]
    producers [``Native.methodSpec,``Certified.referenceSpec,``Islands.Replay.reverse]
  checkModules env [`Theseus.Framework.PureHints,`Theseus.Framework.SaturateGraph,
      `tests.framework.pure.Proposals,`tests.framework.pure.SaturateProposals]
    [] [``Hints.linear,``Hints.modular,``Graph.witness]
  for bad in [[`tests.framework.pure.Absent],
      [`tests.framework.pure.Sites,`tests.framework.pure.Sites],[]] do
    let ok ← try
      let _ ← moduleRoots env bad
      pure true
    catch _ => pure false
    if ok then throwError "accepted invalid module inventory {bad}"

end Theseus.Tests.PureSites.Closures
