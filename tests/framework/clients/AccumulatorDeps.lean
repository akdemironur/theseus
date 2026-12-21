import tests.framework.KernelDeps
import AccumulatorResults

/-! Recheck each consumer, native binding, lifetime proof and executable
    separately. The witness lane joins only at the exact outcomes. -/
namespace Accumulator.Client.Audit
open Lean Theseus Theseus.Logic Theseus.Tests Theseus.Framework
set_option maxHeartbeats 6000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let a := [``Pair.a,``Accumulator.concrete,``Single.spec,``Single.lifetime]
  let other := [``Pair.alternative,``Alt.view,``Alt.spec,``Double.lifetime]
  let raw := [``Pair.clientStepA,``Pair.clientRefuseA,``Pair.clientStepAlternative,
    ``Pair.clientRefuseAlternative]
  let privateRoots := [``Accumulator.advance,``Accumulator.Ready,``Accumulator.Supports,
    ``Accumulator.update,``Accumulator.own,``Alt.advance,``Alt.update,``Alt.own,
    ``Alt.Ready,``Alt.Supports,``Single.stepRun,``Single.getRun,``Single.dispose,``Double.dispose]
  let openOnly := a ++ other ++ raw ++ privateRoots ++ [``Native.query,``Native.Checked,
    ``Library.Execution.witness]
  let core := [``consume,``Check.enter,``Check.pass,``Local.preserve,``Spec.advance,``Spec.get,
    ``Lifetime.declare,``Lifetime.leave,``Effects.total,``verify]
  checkPass env [``step] (``refuse :: openOnly) core
  checkPass env [``refuse] (``step :: openOnly) core
  let noProof := privateRoots ++ [``Library.Execution.witness,``Single.spec,``Double.lifetime,``Alt.spec,``Single.lifetime]
  let checkClient := fun (theoremName rawName openRoot : Name) => checkPass env [theoremName]
    (noProof ++ raw.filter (· != rawName)) [rawName,openRoot,``Native.query,``Native.Checked.entry]
  checkClient ``Native.clientStepA ``Pair.clientStepA ``step
  checkClient ``Native.clientRefuseA ``Pair.clientRefuseA ``refuse
  checkClient ``Native.clientStepAlternative ``Pair.clientStepAlternative ``step
  checkClient ``Native.clientRefuseAlternative ``Pair.clientRefuseAlternative ``refuse

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let raw := [``Pair.clientStepA,``Pair.clientRefuseA,``Pair.clientStepAlternative,
    ``Pair.clientRefuseAlternative]
  let a := [``Pair.a,``Accumulator.concrete,``Single.spec,``Single.lifetime]
  let other := [``Pair.alternative,``Alt.view,``Alt.spec,``Double.lifetime]
  checkPass env [``Single.spec] (other ++ raw)
    [``Pair.a,``Single.stepRun,``Single.getRun,``Guarded.invoke,``Accumulator.update]
  checkPass env [``Alt.spec] (a ++ raw) [``Pair.alternative,``Alt.advance,``Alt.get,``Alt.update]
  let disposal := [``Dispose.leaf,``Dispose.implicit,``Drain.leave,``Indexed.issue_checked,``Batch.retire]
  checkPass env [``Single.lifetime] (other ++ raw)
    (``Single.normalize :: ``Single.dispose :: disposal)
  checkPass env [``Double.lifetime] (a ++ raw)
    (``Double.normalize :: ``Double.dispose :: disposal)
  let common := [``Construction.execute,``Construction.field,``Header.Linked,``consume,
    ``Complete.verified,``VerifiedMain.normal,``adequacy]
  let single := fun (target client input lifetime : Name) =>
    checkPass env [target] (``Library.Execution.witness :: other ++ raw.filter (· != input))
      (a ++ common ++ [client,input,lifetime,``Single.leave])
  let double := fun (target client input lifetime : Name) =>
    checkPass env [target] (``Library.Execution.witness :: a ++ raw.filter (· != input))
      (other ++ common ++ [client,input,lifetime,``Double.leave])
  single ``Single.stepSafe ``Native.clientStepA ``Pair.clientStepA ``Single.stepLifetime
  single ``Single.refuseSafe ``Native.clientRefuseA ``Pair.clientRefuseA ``Single.refuseLifetime
  double ``Double.stepSafe ``Native.clientStepAlternative ``Pair.clientStepAlternative ``Double.stepLifetime
  double ``Double.refuseSafe ``Native.clientRefuseAlternative ``Pair.clientRefuseAlternative
    ``Double.refuseLifetime

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let raw := [``Pair.clientStepA,``Pair.clientRefuseA,``Pair.clientStepAlternative,
    ``Pair.clientRefuseAlternative]
  let joined := fun (target verified witness program : Name) => do
    let other := raw.filter (· != program)
    checkPass env [witness] ([``consume,``Native.query,``Single.spec,``Alt.spec,``VerifiedMain] ++ other)
      [program,``Library.Execution.witness]
    checkPass env [target] other [verified,witness,``VerifiedMain.only]
  joined ``stepA_exact ``Single.stepVerified ``Reachable.stepA ``Pair.clientStepA
  joined ``refuseA_exact ``Single.refuseVerified ``Reachable.refuseA ``Pair.clientRefuseA
  joined ``stepAlternative_exact ``Double.stepVerified ``Reachable.stepAlternative
    ``Pair.clientStepAlternative
  joined ``refuseAlternative_exact ``Double.refuseVerified ``Reachable.refuseAlternative
    ``Pair.clientRefuseAlternative

end Accumulator.Client.Audit
