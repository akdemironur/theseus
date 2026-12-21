import tests.framework.AuditModules
import tests.framework.pure.DispatchSites
import tests.framework.pure.DispatchIntegral
import tests.framework.pure.DispatchChecksum
import tests.framework.pure.DispatchControls
import tests.framework.pure.Native
import tests.framework.pure.Certified
import tests.framework.pure.SaturateDirected
import tests.framework.pure.SaturateReplay

/-! Focused reconstruction inventory. The source proofs use the finite
rule layer but cannot rely on the selector or the comparison answers.
The checksum input is the generated RecurrenceSource library from the
same selection as the Phase 5 recurrence exercise.

The 31 dispatched leaves cover six queue address and arithmetic conditions
plus four concrete memory facts and the advancing head, four list facts,
the two integral conversions and two signed side conditions, and twelve
checksum obligations. The two paired list and queue comparisons are
expression or loop-step obligations. Only the conversion roots check full
call judgments. The counts concern the optional dispatcher alone and
exclude ordinary source steps, explicit premises and the control file.
No timing or default-adoption conclusion follows. -/
namespace Theseus.Tests.DispatchAudit
open Lean Framework Framework.Dispatch Library

#print axioms Dispatched.push
#print axioms Dispatched.pop
#print axioms Dispatched.reverse
#print axioms PureSites.Dispatched.referenceSpec
#print axioms PureSites.Dispatched.methodSpec
#print axioms DispatchChecksum.executed
#print axioms bounded

set_option maxHeartbeats 12000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let blocked := [`Theseus.Applications,`Theseus.Tests.RecurrenceCases,
    `Theseus.Tests.PureSites.Certified,`Theseus.Tests.PureSites.Native,
    `Theseus.Tests.Islands.Replay,`Theseus.Tests.Islands.Directed,
    `Theseus.Framework.Pure.Hints,`Theseus.Framework.Saturate.Graph,
    ``DispatchControls.ambient,``DispatchControls.wrong,``kindOf,``routes]
  checkPass env [``Dispatched.push] blocked
    [``Dispatched.bounds,``PureSites.tail,``Queue.Source.push_def,``Logic.Indexed.eval_subscript,
      ``commit,``outside,``readOwn,``readOther,``oneTurn,``location,``block,``index]
  checkPass env [``Dispatched.queueSpec] blocked [``Dispatched.bounds,``PureSites.queue]
  checkPass env [``Dispatched.reverseVC] blocked [``Dispatched.reverse]
  checkPass env [``Dispatched.pop] (``Circular.slot_advance :: blocked)
    [``Dispatched.advanceHead,``offset,``Islands.Pop.checked,``PureSites.nextHead]
  checkPass env [``Dispatched.reverse] (``IntList.reverse_progress :: blocked)
    [``IntList.reverse_step,``Dispatched.progress,``turn,``exchange,``permutation,``independent,
      ``IntList.Source.reverse_def]
  checkPass env [``PureSites.Dispatched.referenceSpec] blocked
    [``Integral.Reader.binary,``Integral.Width.prove,``Write.spec,``PureSites.referenceLink]
  checkPass env [``PureSites.Dispatched.methodSpec] blocked
    [``Integral.Reader.binary,``Integral.Width.prove,``Integral.Reader.truth,
      ``Output.prove,``PureSites.methodLink]
  checkPass env [``DispatchChecksum.executed] blocked
    [``DispatchChecksum.linked,``DispatchChecksum.safe,``DispatchChecksum.formula,
      ``Recurrence.Pair.normalize,``RecurrenceSource.program,``Int.mul_nonneg,``Int.mul_le_mul]
  checkModules env [`Theseus.Framework.Dispatch,`tests.framework.pure.DispatchSites,
    `tests.framework.pure.DispatchIntegral,`tests.framework.pure.DispatchChecksum,
    `tests.framework.pure.DispatchControls] []
    [``DispatchControls.wrongIndex,``DispatchControls.falseBound,``DispatchControls.wrongSignedCast,
      ``DispatchControls.changedOperator,``DispatchControls.overflow,``Dispatched.push]
  checkModules env [`Theseus.Framework.DispatchMode] [] [``bounded,``kindOf,``routes]

-- This file alone sees all arms. Compare declaration types only after
-- the independent dependency checks, never as evidence of proof replay.
run_meta do
  for (a,b,c) in [
      (``Dispatched.queueSpec,``PureSites.Native.queueSpec,``PureSites.Certified.queueSpec),
      (``PureSites.Dispatched.referenceSpec,``PureSites.Native.referenceSpec,
        ``PureSites.Certified.referenceSpec),
      (``PureSites.Dispatched.methodSpec,``PureSites.Native.methodSpec,``PureSites.Certified.methodSpec),
      (``Dispatched.pop,``Islands.Directed.pop,``Islands.Replay.pop),
      (``Dispatched.reverseVC,``Islands.Directed.reverse,``Islands.Replay.reverse)] do
    let expected := (← getConstInfo a).type
    for other in [b,c] do
      unless ← Meta.isDefEq expected (← getConstInfo other).type do
        throwError "incompatible comparison types for {a} and {other}"
    logInfo m!"matched {a} with {b} and {c}"

end Theseus.Tests.DispatchAudit
