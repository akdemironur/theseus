import EqualResults
import tests.framework.KernelDeps

/-! Check the actual declarations consumed in each proof. The original
one-field layout is shared. None of its old method, initialization or
client result proofs can discharge a countdown operation. -/
namespace Accumulator.Client.Capacity
open Lean Theseus Theseus.Framework Theseus.Logic Theseus.Tests
set_option maxHeartbeats 7000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let old := [``Accumulator.advance,``Accumulator.get,``Accumulator.update,``Accumulator.spec,
    ``Single.spec,``Single.lifetime,``Single.stepComplete,``Single.refuseComplete,
    ``Alt.spec,``Double.lifetime,``Pair.alternative,``Pair.clientStepA,``Pair.clientRefuseA]
  let witness := ``Library.Execution.witness
  let priv := [``Equal.spec,``Equal.view,``Equal.run,``lifetime,``Single.leave,``own,
    ``Pair.a,``concrete,``Ready]
  let openOnly := [``Pair.equalA,``Pair.equalStep,``Pair.equalRefuse,``Native.query,witness]
  let core := [``verify,``consume,``Spec.advance,``Spec.get,``Lifetime.declare,
    ``Lifetime.leave,``Effects.total]
  checkPass env [``step] (old ++ priv ++ openOnly) core
  checkPass env [``refuse] (old ++ priv ++ openOnly) core
  checkPass env [``stepOpen] (``Pair.equalRefuse :: witness :: old ++ priv)
    [``step,``Native.query,``oneChecked,``Pair.equalStep,``Native.Checked.entry]
  checkPass env [``refuseOpen] (``Pair.equalStep :: witness :: old ++ priv)
    [``refuse,``Native.query,``twoChecked,``Pair.equalRefuse,``Native.Checked.entry]
  checkPass env [``Equal.spec] (``Pair.equalStep :: ``Pair.equalRefuse :: witness :: old)
    [``Pair.equalA,``Equal.layout,``Equal.accepts,``Equal.reflects,``Equal.run,``Equal.observe,
      ``Equal.changed,``Equal.update,``Guarded.invoke,``Located.decrease,``methodBinary]
  let required := [``Pair.equalA,``Equal.spec,``issue,``initialized,``lifetime,
    ``Construction.execute,``Exec.intField,``Indexed.issue_checked,``Single.leave,
    ``Single.dispose,``Batch.retire,``Complete.verified,``VerifiedMain.normal,``adequacy]
  let inspect := fun (raw other client build life safe verified exampleRoot result : Name) => do
    checkPass env [safe] (other :: witness :: old)
      (required ++ [raw,client,build,life,verified])
    checkPass env [exampleRoot] (other :: ``Pair.equalA :: ``Native.query ::
      ``VerifiedMain :: old ++ priv) [raw,witness]
    checkPass env [result] (other :: old) [verified,exampleRoot,``VerifiedMain.only]
  inspect ``Pair.equalStep ``Pair.equalRefuse ``stepOpen ``stepConstruct ``stepLifetime
    ``stepSafe ``stepVerified ``stepWitness ``stepExact
  inspect ``Pair.equalRefuse ``Pair.equalStep ``refuseOpen ``refuseConstruct ``refuseLifetime
    ``refuseSafe ``refuseVerified ``refuseWitness ``refuseExact
  logInfo "checked the two unchanged client proofs, fresh bindings, provider, links and witnesses"

end Accumulator.Client.Capacity
