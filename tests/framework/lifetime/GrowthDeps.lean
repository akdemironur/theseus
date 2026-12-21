import tests.framework.KernelDeps
import GrowthCases
import GrowthRollback
import GrowthWitness

/-! Keep reachability out of the universal proof. Require the public
    client, the new provider and the guard-to-release derivation in the
    linked proof. Check the exceptional inner cut separately. -/
namespace GrowthReplay.Audit
open Lean Theseus Tests Library Library.Mini Framework.LifetimeGrowth

set_option maxHeartbeats 8000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [``witness,``initial_sound]
  let provider := [``GrowthReplay.execute,``Applications.Rebuild.fill,``Applications.Rebuild.commit,
    ``Applications.Rebuild.no_table,``Applications.Rebuild.Scan.Frame.dropTemp,
    ``Applications.Rebuild.refund,``Applications.Rebuild.publish_storage]
  let cleanup := [``GrowthReplay.retire,``GrowthReplay.enter,``GrowthReplay.suffix,
    ``AtFree.releaseTable,``beforeFree,``Backing.dropTable,``GrowthReplay.call,``prefixRun,``retirement,
    ``unique,``IndexedCut.bind,``Logic.Indexed.heap.exchange,``tableBatch.unique,
    ``Clear.iteration,``Tracked.delete]
  checkPass env [``GrowthReplay.growth] blocked (``IndexedCut.rule :: provider)
  checkPass env [``GrowthReplay.unwind] (``Applications.Rebuild.Scan.Frame.dropTemp :: blocked)
    (``GrowthReplay.drop :: ``Framework.Retirement.raised :: cleanup)
  checkPass env [``runClient]
    ([``install,``GrowthReplay.execute,``Mini.implementation,``Mini.Ready,``Mini.destructor,
      ``Mini.concrete,``Push.implementation,``Reserve.implementation] ++ blocked)
    [``Caller.complete,``Caller.fill,``Caller.rollbackRule,``Caller.reuseRule,``Caller.close]
  checkPass env [``GrowthReplay.verified]
    ([``Mini.implementation,``Mini.destructor,``Push.implementation,``Reserve.implementation] ++ blocked)
    ([``closed,``runClient,``install,``push,``reserve,``inWrapper,``GrowthReplay.destructor,
      ``IndexedCut.rule] ++ provider ++ cleanup)
  checkPass env [``exactAnswer] [] [``GrowthReplay.verified,``witness]
  checkPass env [``noStrongBudget,``noLostEntry,``noSwappedWord,``publish] blocked
    [``refusal,``History.FailureAt.stop,``Caller.destruction_bill,``Grow.Completed.invalidates]

end GrowthReplay.Audit
