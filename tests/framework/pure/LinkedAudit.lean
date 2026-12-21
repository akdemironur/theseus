import tests.framework.AuditModules
import tests.framework.pure.LinkedClient
import tests.framework.pure.LinkedControls
import Theseus.Framework.PureHints

/-! The bounded producer and reference proofs are checked downstream.
Compare whole theorem types by kernel conversion, including implicit
arguments, the actual memory expression and the final code and stack. -/
namespace Theseus.Tests.LinkedAudit
open Lean Framework.Pure Library Applications

theorem foundCarry : Hints.linear LinkedRoom.rows LinkedRoom.keep =
    some LinkedRoom.carry := by decide
theorem foundSlot : Hints.linear LinkedRoom.rows LinkedRoom.available =
    some LinkedRoom.allocate := by decide
theorem noExtra : Hints.linear LinkedRoom.rows LinkedControls.twoSlots = none := by decide

#print axioms foundCarry
#print axioms foundSlot
#print axioms noExtra

set_option maxHeartbeats 18000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (candidate,prior) in
      [(``LinkedRoom.debit,``LinkedControls.direct),
       (``LinkedReverse.loop,``IntList.reverse_loop),
       (``LinkedReverse.stable,``IntList.reverse_stable),
       (``LinkedReverse.path,``IntList.reverse),
       (``LinkedReverse.silent,``IntList.reverse_no_allocation),
       (``LinkedReverse.stable,``Nodes.stableTurn),
       (``LinkedReverse.path,``Nodes.reversePath),
       (``LinkedReverse.silent,``Nodes.reverseSilent),
       (``LinkedReverse.offer,``Nodes.reverse),
       (``LinkedReverse.verified,``IntList.verified)] do
    let .thmInfo a ← getConstInfo candidate | throwError "not a theorem {candidate}"
    let .thmInfo b ← getConstInfo prior | throwError "not a theorem {prior}"
    unless a.levelParams == b.levelParams && Kernel.isDefEqGuarded env {} a.type b.type do
      throwError "different endpoint from {prior} at {candidate}"
    logInfo m!"{candidate} matches {prior}"
  let forbidden := [`Theseus.Tests.LinkedControls,`Theseus.Tests.LinkedAudit,
    `Theseus.Framework.Pure.Hints,``IntList.reverse_loop,``IntList.reverse_stable,``IntList.reverse,
    ``IntList.reverse_no_allocation,``IntList.invoke_spec,``IntList.implementation,``IntList.verified,
    ``Nodes.stableTurn,``Nodes.reversePath,``Nodes.reverseSilent,``Nodes.reverse,``Nodes.invoke,
    ``Nodes.implementation]
  let arithmetic := [``LinkedRoom.debit,``LinkedRoom.carry,``LinkedRoom.allocate,
    ``LinkedRoom.localSlot,``LinkedRoom.nextBudget,``LinkedRoom.context,
    ``Linear.replay,``Linear.check,``Linear.run]
  let step := arithmetic ++ [``LinkedReverse.loop,``IntList.reverse_step,``IntList.Turn.step,
    ``IntList.publish_head,``IntList.Turn.flip_writes]
  let invocation := step ++ [``LinkedReverse.stable,``IntList.Source.reverse_def,
    ``Method.stable_enter,``Method.stable_leave]
  let publicRule := invocation ++ [``LinkedReverse.path,``Nodes.realize,
    ``IntList.Ready.reverse_effect,``IntList.representation.exchange]
  checkPass env [``LinkedRoom.debit] forbidden arithmetic
  checkPass env [``LinkedReverse.loop] forbidden step
  checkPass env [``LinkedReverse.silent] forbidden invocation
  checkPass env [``LinkedReverse.offer] forbidden publicRule
  checkPass env [``LinkedReverse.verified] forbidden
    (publicRule ++ [``LinkedReverse.offer,``IntList.linked,``IntList.Client.verify,
      ``IntList.construct_spec,``IntList.destroy_spec,``Nodes.empty,``Nodes.clear,
      ``Nodes.push,``Nodes.pop])
  checkModules env [`tests.framework.pure.LinkedRoom,`tests.framework.pure.LinkedReverse,
    `tests.framework.pure.LinkedClient] forbidden
    (publicRule ++ [``LinkedReverse.verified,``LinkedReverse.silent])
  checkModules env [`tests.framework.pure.LinkedControls]
    [`Theseus.Framework.Pure.Hints,`Theseus.Tests.LinkedReverse,``LinkedRoom.debit]
    [``LinkedControls.direct,``LinkedControls.sizes,``LinkedControls.omitted,
      ``LinkedControls.selfReference,``LinkedControls.unrelated,``LinkedControls.wrongCut,
      ``LinkedControls.lostCharge,``LinkedControls.exhausted,``LinkedControls.stronger,
      ``LinkedControls.tight]
  let separate := [`Theseus.Tests.LinkedRoom,`Theseus.Tests.LinkedReverse,`Theseus.Framework.Pure]
  checkPass env [``LinkedControls.direct] separate []
  checkPass env [``IntList.verified] separate
    [``IntList.invoke_spec,``IntList.reverse,``IntList.reverse_stable,
      ``IntList.reverse_loop,``IntList.reverse_step,``IntList.Client.verify]
  checkPass env [``Nodes.reverse] separate [``Nodes.realize,``Nodes.reversePath,``Nodes.stableTurn]
  checkPass env [``foundCarry,``foundSlot,``noExtra]
    [``LinkedRoom.debit,`Theseus.Tests.LinkedReverse] [``Hints.linear]

end Theseus.Tests.LinkedAudit
