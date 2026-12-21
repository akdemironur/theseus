import ShiftResults
import StableControls
import tests.framework.AuditParts

/-! Compare kernel statements and proof dependencies, including the
opaque bodies of all imported declarations in the experiment. -/
namespace ShiftComparison
open Lean Theseus Tests Framework Library Logic Combined ShiftRoutes
set_option maxHeartbeats 8000000

run_meta do
  let env ← getEnv
  for (actual,expected) in [(``DirectA.advance,``LinkedShift.advance),
      (``DirectB.destroy,``LinkedShift.destroy)] do
    unless ← Meta.isDefEq (← getConstInfo actual).type (← getConstInfo expected).type do
      throwError "different local cut at {actual} and {expected}"
  let old := [`Transported,`LinkedShift,``Transport.method,``Transport.segment,
    ``ShiftTest.mapA,``ShiftTest.mapB,``TransportSource.localA,``TransportSource.localB,
    ``TransportSource.publicA,``TransportSource.publicB,``Accumulator.advance,``Accumulator.update,
    ``OwnerDestroy.destroy,``OwnerDestroy.Ready.invoke,``OwnerDestroy.Ready.teardown,``OwnerDestroy.retire]
  let rebuilt := [``DirectA.realize,``DirectA.stepRun,``DirectB.realize,``DirectB.path]
  let generic := [`GeneralA,`GeneralB]
  let resolver := [`Pair.Stable]
  let fromPrefix := [`PrefixBinding,``aggregateB]
  let a := [``DirectA.update,``Guarded.early,``Guarded.allow,``Located.assign,``Indexed.write]
  let b := [``OneField.enter,``OneField.teardown,``Unique.Target.delete,
    ``Dynamic.delete,``Dynamic.delete_null,``Indexed.heap.exchange]
  checkPass env [``DirectA.advance] old (a ++ [``DirectA.stepRun,``DirectA.realize,``DirectA.lookupBA])
  checkPass env [``DirectB.destroy] old (b ++ [``DirectB.path,``DirectB.realize,``DirectB.binding])
  let disabled := old ++ rebuilt ++ resolver ++ fromPrefix
  let mixed := [``Pair.clientBA,``Pair.clientAB,``Pair.ab,``Pair.ba]
  checkPass env [``GeneralA.source] (disabled ++ mixed ++ [``Pair.b]) [``GeneralA.provider,``Pair.a]
  checkPass env [``GeneralB.source] (disabled ++ mixed ++ [``Pair.a]) [``GeneralB.provider,``Pair.b]
  checkPass env [``prefixA] (old ++ generic ++ resolver)
    (a ++ [``DirectA.realize,``Native.baChecked,``ShiftTest.aShifted])
  checkPass env [``prefixB] (old ++ generic ++ resolver)
    (b ++ [``DirectB.realize,``Native.abChecked,``PrefixBinding.extend,``aggregateB])
  checkPass env [``manualA] disabled [``GeneralA.target,``GeneralA.provider]
  checkPass env [``manualB] disabled [``GeneralB.target,``GeneralB.provider]
  let normalized := [``Pair.Stable.normalize,``Pair.Stable.resolve,``Pair.Stable.Site.certify,
    ``Pair.Stable.compareBody]
  let blocked := old ++ rebuilt ++ fromPrefix ++ [``GeneralA.target,``GeneralB.target,``DirectB.binding]
  checkPass env [``stableA] blocked
    (normalized ++ [``GeneralA.provider,``Pair.Stable.lookupA,``Pair.Stable.matchA])
  checkPass env [``stableB] blocked
    (normalized ++ [``GeneralB.provider,``Pair.Stable.bindingB,``Pair.Stable.matchB])
  let common := [``Transport.method,``Transport.segment,``Transport.Shift.Checked.link]
  let direct := [`DirectA,`DirectB] ++ generic ++ resolver ++ fromPrefix
  checkPass env [``transportA] direct (common ++ [``TransportSource.localA,``Install.advanceBA,
    ``Transported.advance,``AdvanceRegion.enters,``ShiftTest.mapA])
  checkPass env [``transportB] direct (common ++ [``TransportSource.localB,``Install.destroyAB,
    ``Transported.destroy,``DestroyRegion.enters,``ShiftTest.mapB])

run_meta do
  let env ← getEnv
  let linksA := [(``prefixA,``prefixBA,``ShiftResults.prefixBA),
    (``manualA,``manualBA,``ShiftResults.manualBA),(``stableA,``stableBA,``ShiftResults.stableBA),
    (``transportA,``transportBA,``ShiftResults.transportBA)]
  let linksB := [(``prefixB,``prefixAB,``ShiftResults.prefixAB),
    (``manualB,``manualAB,``ShiftResults.manualAB),(``stableB,``stableAB,``ShiftResults.stableAB),
    (``transportB,``transportAB,``ShiftResults.transportAB)]
  let allMethods := (linksA ++ linksB).map Prod.fst
  let withoutWitness := [`Combined.Reachable,``RollbackTrace.record,``Execution.witness,
    ``LinkedShift.seven,`Combined.Install.completeAB,`Combined.Install.completeBA]
  let common := [``Combined.verify,``Header.Linked,``Owner.Move.transferRule,``Indexed.issue_checked]
  let inspect := fun (linked : Name) (methodComplete : List (Name × Name × Name))
      (other native proof witness storage : Name) => do
    checkPass env [linked] (allMethods ++ withoutWitness ++ [other,``Install.advanceBA,``Install.destroyAB])
      (native :: common)
    checkPass env [witness,storage] [other,`Combined.Install,``Combined.verify,`Owner.Client,`ShiftRoutes]
      [``RollbackTrace.record_sound,``AllocationTrace.record_sound]
    for (op,link,observation) in methodComplete do
      let blocked := (allMethods.erase op) ++ [other]
      checkPass env [link] (blocked ++ withoutWitness)
        (op :: linked :: native :: proof :: common)
      checkPass env [observation] blocked
        [link,op,``ShiftResults.certify,``VerifiedMain.normal,``adequacy,
          ``Owner.Client.Complete.observes,``closed_post,witness,storage]
  inspect ``ShiftClients.linkBA linksA ``Pair.clientAB ``Native.clientBA ``Install.observerBA
    ``Reachable.walkBA ``Reachable.storageBA
  inspect ``ShiftClients.linkAB linksB ``Pair.clientBA ``Native.clientAB ``Install.specAB
    ``Reachable.walkAB ``Reachable.storageAB

run_meta do
  checkParts (← getEnv)
    [`DirectA,`DirectB,`PrefixBinding,`Stable,`StableControls,`GeneralA,`GeneralB,
      `ShiftClients,`ShiftRoutes,`ShiftResults] [] [``DirectA.rejectBody,``DirectB.rejectOldRead,
      ``Pair.Stable.changedLookup,``Pair.Stable.changedCleanup,``Pair.Stable.ambiguous,
      ``ShiftResults.sameTrace,``ShiftResults.rejectReversed,``ShiftClients.mismatch]

end ShiftComparison
