import ReplacementControls
import tests.framework.AuditModules

namespace Theseus.Tests.Replacement
open Lean Library.Unique Applications Framework.Automatic

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for name in [`Theseus.Library.Unique.Second, `Theseus.Library.Unique.Link,
      `Theseus.Applications.OwnerClientB, `Theseus.Applications.OwnerLaunchB,
      `Theseus.Applications.OwnerClientLink, `Theseus.Applications.OwnerExact] do
    if env.header.moduleNames.contains name then throwError "old caller imported {name}"
  let old := [`Theseus.Library.Unique.Caller.second, `Theseus.Library.Unique.Client,
    `Theseus.Library.Unique.completeB, `Theseus.Library.Unique.verifiedB,
    `Theseus.Applications.Owning.second, `Theseus.Applications.Owning.callerB,
    `Theseus.Applications.Owning.completeB, `Theseus.Applications.Owning.verifiedB,
    `Theseus.Applications.Owning.Launch, `Theseus.Applications.Owning.exactB]
  let noWitness := old ++ [``witnessB,``historyB,`Theseus.Library.Execution,`Theseus.run]
  let publicOnly := noWitness ++ [``programB,``entryB,``linkB,``library,`Theseus.Library.Unique.concrete,
    `Theseus.Applications.Owner]
  checkModules env [`ReplacementSpan,`ReplacementExit,`ReplacementClient,`ReplacementMain]
    publicOnly [``client,``Checked.observation,``Receipt.walk]
  checkPass env [``client] publicOnly
    [``movements,``Span.join,``Span.cons,``Span.inspect,``guardFalse,``gone,``readAt,
     ``prepare,``replace,``readopt,``acquire,``clear,``throwRead,``recover,``catchInt,
     ``Owning.empty,``Owning.fresh,``Owning.assign,``Owning.self,``Owning.take,
     ``Owning.get,``Owning.read,``Owning.resetNew,``Owning.resetNull,``Spec.readopt,
     ``View.actions,``Destroy.leave,``Library.Catch.issue,``Library.Catch.retire,
     ``Library.Catch.return_value,``startUnwind]
  checkModules env [`ReplacementLink] noWitness [``verified,``holes,``allPaths]
  for root in [``verified,``holes,``allPaths] do
    checkPass env [root] noWitness [``client,``entryB,``linkB,``Owner.implementation,``programB]
  checkPass env [``witnessB] [`Theseus.Tests.Replacement,``Owner.implementation] [``programB]
  checkModules env [`ReplacementControls] old
    [``witnessB,``allPaths,``actualCuts,``noLoss,``assignment,``noCopy,``asset.exclusive,
     ``wrongReceipt,``reordered,``forgotten,``staleGeneration,``noHandler,``exactResult]
end Theseus.Tests.Replacement
