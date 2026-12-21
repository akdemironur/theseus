import tests.framework.KernelDeps
import LinkedShift

/-! Keep the source proofs independent of the combined translation
    units. Confirm both uses actually depend on the same transport
    theorem and on the proper linked imports. -/
namespace ShiftAudit
open Lean Theseus.Tests Theseus.Framework.Transport
set_option maxHeartbeats 6000000

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let assembled := [``Pair.ab,``Pair.ba,``Pair.clientAB,``Pair.clientBA]
  checkPass env [``TransportSource.localA] (``Pair.b :: assembled)
    [``Pair.a,``Accumulator.advance,``Accumulator.update]
  checkPass env [``TransportSource.localB] (``Pair.a :: assembled)
    [``Pair.b,``OwnerDestroy.Ready.invoke,``OwnerDestroy.Ready.teardown,``OwnerDestroy.retire]
  let localProofs := [``TransportSource.localA,``TransportSource.localB,
    ``Accumulator.advance,``Accumulator.Ready.guard,``Accumulator.Ready.write,
    ``OwnerDestroy.Ready.invoke,``OwnerDestroy.Ready.teardown]
  checkPass env [``AdvanceRegion.enters] localProofs
    [``Region.numeric,``Region.assign,``Region.store,``Region.choose]
  checkPass env [``DestroyRegion.enters] localProofs
    [``Action.deallocate,``Action.deleteNull,``Action.destroyMembers,``Action.endObject]
  let common := [``method,``segment,``Shift.Checked.link,``Action.heap_eq,``Edge.steps]
  let a := [``TransportSource.localA,``ShiftTest.mapA,``AdvanceRegion.enters,
    ``Pair.Bindings.combinedBA,``Pair.clientBA]
  let b := [``TransportSource.localB,``ShiftTest.mapB,``DestroyRegion.enters,
    ``Pair.Bindings.combinedAB,``Pair.clientAB]
  checkPass env [``LinkedShift.advance] b (common ++ a)
  checkPass env [``LinkedShift.destroy] a (common ++ b)
  checkPass env [``LinkedShift.resume] a
    (common ++ b ++ [``TransportSource.framedB,``TransportSource.getLinked])
  checkPass env [``LinkedShift.seven] a
    (common ++ b ++ [``TransportWitness.issuedAB,``TransportSource.getLinked])
end ShiftAudit
