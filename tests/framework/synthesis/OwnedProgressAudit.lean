import OwnedProgressCases
import tests.framework.PhysicalCalls
import tests.framework.KernelDeps

namespace Theseus.Tests.LocalPrimitive
open Lean Framework

#print axioms guardRun
#print axioms bodyRun
#print axioms LocalPrimitive.laws
#print axioms verified

set_option maxHeartbeats 4000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (new,prior) in [(``LocalPrimitive.laws,``JointPartial.laws),
      (``verified,``PhysicalPartial.verified)] do
    unless Kernel.isDefEqGuarded env {} (← getConstInfo new).type (← getConstInfo prior).type do
      throwError "{new} differs from {prior}"
    logInfo m!"{new} matches {prior}"
  -- Discriminator at the identical Checked type. The original package
  -- uses the closed charge to justify local execution.
  checkPass env [``PhysicalPartial.verified] [``verified,``JointLoop.Model.guardRoom,
      ``JointLoop.Model.moveRoom] [``JointPartial.cost,``JointPartial.laws]
  let blocked := [``JointPartial.cost,``JointPartial.start,
    ``JointPartial.laws,``PhysicalPartial.cost,``PhysicalPartial.verified,
    ``JointDrain.cost,``JointDrain.laws,``PhysicalDrain.verified]
  let guard := [``guardRun,``JointLoop.Model.guardRoom,``JointLoop.Model.guardSlots,
    ``JointLoop.Model.enabled,``JointLoop.Model.chargeStop,``JointPartial.guardPath]
  let body := [``bodyRun,``JointLoop.Model.moveRoom,``JointLoop.Model.moveResidual,
    ``JointLoop.Model.guardResidual,``JointLoop.Model.moveSlots,``JointLoop.Model.movePaid,
    ``JointLoop.Model.chargeMove,``JointPartial.bodyPath]
  checkPass env [``guardRun] (``JointPartial.bodyPath :: blocked) guard
  checkPass env [``bodyRun] (``JointPartial.guardPath :: blocked) body
  checkPass env [``verified] blocked
    (guard ++ body ++ [``LocalPrimitive.laws,``JointDrain.exchange,``JointPartial.shape,
      ``PhysicalPartial.guard,``PhysicalPartial.comparison,``PhysicalPartial.matchesPlan,
      ``PhysicalDrain.consumeEdits,``PhysicalDrain.writeHead,``PhysicalDrain.remove])
  -- A suffix uses a compiler-shared list matcher named under consumed.
  -- Reject the definition itself by exact identity and report all descendants.
  let mut seen : NameSet := {}
  let mut todo := [``verified]
  while let name :: rest := todo do
    todo := rest
    if seen.contains name then continue
    seen := seen.insert name
    if name == ``JointPartial.consumed then throwError "uses the consumed-prefix definition"
    if (``JointPartial.consumed).isPrefixOf name then logInfo m!"shared auxiliary {name}"
    let some ci := env.checked.get.find? name | throwError "missing {name}"
    todo := ci.type.getUsedConstants.toList ++ todo
    if let some val := ci.value? (allowOpaque := true) then
      todo := val.getUsedConstants.toList ++ todo
    if let .inductInfo ind := ci then todo := ind.ctors ++ todo
  logInfo "Local primitive dependency checks passed"

end Theseus.Tests.LocalPrimitive

namespace Theseus.Tests.OwnedProgress
open Lean Framework Framework.Physical

#print axioms impact
#print axioms Impact.apart

set_option maxHeartbeats 16000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for (new,prior) in [(``generated,``JointPartial.drainUntil),
      (``generated,``JointPartial.inferred),(``whole,``PhysicalPartial.whole),
      (``three,``PhysicalPartial.three)] do
    unless Kernel.isDefEqGuarded env {} (← getConstInfo new).type (← getConstInfo prior).type do
      throwError "{new} has different type from {prior}"
    logInfo m!"{new} matches {prior}"
  let banned := [``JointPartial.drainUntil,``JointPartial.inferred,``JointPartial.start,
    ``JointPartial.endpoint,``PhysicalPartial.whole,``PhysicalPartial.three,``PhysicalPartial.cost,
    ``JointPartial.Witness.Initial.whole,``JointPartial.Witness.Initial.invoke,
    ``Physical.Checked.walk,``Physical.Checked.rule,``JointLoop.Model.Laws.atTest,
    ``JointLoop.Model.Laws.rule,``JointLoop.Model.Laws.traversal,``JointLoop.Model.Joint.descent,
    ``JointPartial.cost,``JointPartial.laws,``PhysicalPartial.verified,``JointDrain.cost,``JointDrain.laws,
    ``PhysicalDrain.verified,``PhysicalPartial.compile,``PhysicalPartial.outside,
    ``Propagation.Verified.cover,``Propagation.charge,`Theseus.Tests.Separate]
  let numeric := [``certificate,``success,``proposal,``Propagation.accepted,``Propagation.constrained,
    ``Propagation.Verified.init,``Propagation.Verified.read,``Propagation.Verified.step]
  let physical := [``walk,``advance,``account,``While.account,``Physical.Checked.advance,
    ``Physical.Checked.stop,``Table.Matches.cost,``Table.Matches.balance,``Table.Matches.stop,
    ``Accumulated.extend,``Edits.frame,``JointLoop.Model.Prefix.advance,``JointLoop.Model.Laws.cleanup,
    ``JointPartial.guardPath,``JointPartial.bodyPath,``JointDrain.exchange,``LocalPrimitive.verified,
    ``LocalPrimitive.guardRun,``LocalPrimitive.bodyRun,``JointLoop.Model.guardRoom,
    ``JointLoop.Model.moveRoom,``JointLoop.Model.moveResidual,``JointLoop.Model.movePaid,
    ``PhysicalPartial.comparison,``PhysicalDrain.writeHead,``PhysicalDrain.remove]
  let roots := [``execute,``live,``balance,``capacity,``count,``releasedAt,``Frame.gone,
    ``Report.paid,``Report.last,``Report.stop,``impact,``Impact.apart,``Table.Matches.fold,
    ``Table.Matches.last,``Table.Matches.next,``Summary.outside,
    ``Summary.protect,``Frame.kept,``JointPartial.enter,``JointPartial.leave,
    ``JointPartial.program,``JointPartial.drainDecl]
  checkPass env [``generated] (`Theseus.Tests.JointPartial.Witness :: banned)
    (numeric ++ physical ++ roots ++ [``Logic.Indexed.agreement,``Logic.Indexed.Rule.inspect])
  for witness in [``three,``firstHit] do
    checkPass env [witness] (``generated :: banned)
      (numeric ++ physical ++ roots ++ [``whole,``JointPartial.Witness.filled])
  -- Table.turn reads spent from each candidate row. No suffix bill
  -- or cumulative charge is needed to derive the affected identities.
  checkPass env [``impact] (banned ++ [``walk,``balance,``capacity,``JointLoop.Model.cost,
      ``Table.cost,``JointLoop.Model.chargeMove,``JointLoop.Model.chargeStop]) [``Table.Matches.fold,``JointPartial.shape,``released,``writes,``spent]
  let oldCost := [``JointLoop.Model.Cleanup.count]
  checkPass env [``live] (banned ++ oldCost) (numeric ++ [``capacity,``balance,``PhysicalPartial.matchesPlan])
  checkPass env [``count] (banned ++ oldCost ++ [``capacity,``balance])
    [``Report.paid,``Report.last,``Report.stop,``JointPartial.partition]
  checkPass env [``wrongFinal] [``walk] [``Propagation.charge,``PhysicalPartial.paidStop]
  checkPass env [``noExtraRelease] banned [``Frame.gone,``Edits.frame,``JointLoop.Model.priorTest]

end Theseus.Tests.OwnedProgress
