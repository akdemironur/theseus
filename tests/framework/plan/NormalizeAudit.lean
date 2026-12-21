import tests.framework.KernelDeps
import tests.framework.plan.NormalizeBorrow
import tests.framework.plan.NormalizeScan
import tests.framework.plan.NormalizeControls

/-!
A reuse counter records returning the existing representative, without
claiming that the input occurrences occupied distinct allocations. Nodes
count expanded Lean expression occurrences. Distinct and hit counts refer
only to the approved pure fragment and are local to lexical scopes.
The reduction control runs the same measurement but submits the original
term. Helpers and the complete scan are metered separately. No timing or
memory conclusion follows from a lower occurrence count alone.
-/
namespace Theseus.Tests.Normalization
open Lean Framework.Normalize

#print axioms Measure.sound
#print axioms Borrow.prefixStore
#print axioms Borrow.restoreRange
#print axioms Borrow.lendRange
#print axioms Borrow.restoreUpdated
#print axioms NormalizeScan.reduction
#print axioms NormalizeScan.scan
#print axioms NormalizeScan.staged

set_option maxHeartbeats 9000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let never := [`Theseus.Applications.Spatial,`WhileSearch,
    ``Applications.Seek.Operations.traverse,`Theseus.Applications.Seek.implementationAt,
    `Theseus.Applications.Seek.genericAt,``prepare,``validate]
  let borrow := [``Logic.Indexed.slice.focus,``Logic.Indexed.slice.join,``Logic.Indexed.slice.split]
  checkPass env [``Borrow.reduction] (never ++ [``Borrow.shared,``Borrow.staged,``Measure.sound]) borrow
  checkPass env [``Borrow.shared] (never ++ [``Borrow.reduction,``Borrow.staged,``Measure.sound]) borrow
  checkPass env [``Borrow.prefixStore,``Borrow.lendRange,``Borrow.restoreRange,``Borrow.restoreUpdated]
    (never ++ [``Borrow.shared,``Borrow.reduction]) (borrow ++ [``Borrow.staged,``Measure.sound])
  let scan := [``NormalizeScan.site,``NormalizeScan.search,``NormalizeScan.release,
    ``Applications.Seek.Operations.inspect,``Applications.Seek.Operations.increment,
    ``Applications.Seek.Operations.leave,``Applications.Seek.Operations.stop,``Framework.VC.Plan.run]
  checkPass env [``NormalizeScan.reduction]
    (never ++ [``NormalizeScan.scan,``NormalizeScan.staged,``Measure.sound])
    (``NormalizeScan.directStep :: scan)
  checkPass env [``NormalizeScan.scan]
    (never ++ [``NormalizeScan.reduction,``NormalizeScan.staged,``NormalizeScan.directStep,``Measure.sound])
    (``NormalizeScan.sharedStep :: scan)
  checkPass env [``NormalizeScan.staged]
    (never ++ [``NormalizeScan.reduction,``NormalizeScan.scan,``NormalizeScan.directStep,``NormalizeScan.sharedStep])
    (scan ++ [``NormalizeScan.stagedStep,``Measure.bound,``Measure.sound,``Measure.prior])

end Theseus.Tests.Normalization
