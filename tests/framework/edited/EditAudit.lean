import Reject
import tests.framework.AuditModules

namespace Edited
open Lean Theseus Theseus.Tests

set_option maxHeartbeats 10000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let hidden := [``Pair.priorA,``Pair.badClientAB,``Library.Execution.witness]
  checkModules env [`Reselect] hidden [``reselected,``localRule,``linkedRule,``releaseB,``resumeA]
  checkPass env [``Accumulator.spec] (hidden ++ [``Pair.ab,``Pair.clientAB])
    [``Pair.a,``Accumulator.Ready.write,``Accumulator.advance,``Accumulator.update]
  checkPass env [``linkedRule] hidden [``localLink,``Accumulator.Client.Single.stepRun,
    ``Accumulator.Client.Single.getRun,``Accumulator.update]
  checkPass env [``TransportSource.localB] (hidden ++ [``Pair.a,``Pair.ab,``Pair.clientAB])
    [``Pair.b,``OwnerDestroy.Ready.invoke,``OwnerDestroy.Ready.teardown,``OwnerDestroy.retire]
  checkPass env [``releaseB] hidden [``TransportSource.localB,``Transported.destroy,``ShiftTest.mapB,
    ``link,``DestroyRegion.enters]
  checkPass env [``resumeA] hidden [``TransportSource.localB,``Transported.resume,``ShiftTest.mapB,
    ``linkedRule,``link]
  checkModules env [`Reject] [``releaseB,``resumeA,``localRule,``linkedRule]
    [``rejectOldPrefix,``rejectIncompatible,``changedResult,``goodResult,``refuted]

end Edited
