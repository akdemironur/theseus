import OwnedProgressCases
import tests.framework.PhysicalCalls
import tests.framework.KernelDeps

namespace Theseus.Tests.OwnedProgress
open Lean Framework Framework.Physical

set_option maxHeartbeats 12000000 in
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
    ``Propagation.Verified.cover,``Propagation.charge,`Theseus.Tests.Separate]
  let numeric := [``certificate,``success,``proposal,``Propagation.accepted,``Propagation.constrained,
    ``Propagation.Verified.init,``Propagation.Verified.read,``Propagation.Verified.step]
  let physical := [``walk,``advance,``account,``While.account,``Physical.Checked.advance,
    ``Physical.Checked.stop,``Table.Matches.cost,``Table.Matches.balance,``Table.Matches.stop,
    ``Accumulated.extend,``Edits.frame,``JointLoop.Model.Prefix.advance,``JointLoop.Model.Laws.cleanup,
    ``JointPartial.guardPath,``JointPartial.bodyPath,``JointDrain.exchange,``PhysicalPartial.verified,
    ``PhysicalPartial.comparison,``PhysicalDrain.writeHead,``PhysicalDrain.remove]
  let roots := [``execute,``live,``balance,``capacity,``count,``releasedAt,``Frame.gone,
    ``Report.paid,``Report.last,``Report.stop,``PhysicalPartial.compile,``PhysicalPartial.outside,
    ``Summary.protect,``Frame.kept,``JointPartial.enter,``JointPartial.leave,
    ``JointPartial.program,``JointPartial.drainDecl]
  checkPass env [``generated] (`Theseus.Tests.JointPartial.Witness :: banned)
    (numeric ++ physical ++ roots ++ [``Logic.Indexed.agreement,``Logic.Indexed.Rule.inspect])
  for witness in [``three,``firstHit] do
    checkPass env [witness] (``generated :: banned)
      (numeric ++ physical ++ roots ++ [``whole,``JointPartial.Witness.filled])
  -- The imported primitive package proves its local room side conditions
  -- with JointPartial.cost. Neither public conversion below can use it.
  let oldCost := [``JointPartial.cost,``JointPartial.laws,``PhysicalPartial.compile,
    ``JointLoop.Model.Cleanup.count]
  checkPass env [``live] (banned ++ oldCost) (numeric ++ [``capacity,``balance,``PhysicalPartial.matchesPlan])
  checkPass env [``count] (banned ++ oldCost ++ [``capacity,``balance])
    [``Report.paid,``Report.last,``Report.stop,``JointPartial.partition]
  checkPass env [``wrongFinal] [``walk] [``Propagation.charge,``PhysicalPartial.paidStop]
  checkPass env [``noExtraRelease] banned [``Frame.gone,``Edits.frame,``JointLoop.Model.priorTest]

end Theseus.Tests.OwnedProgress
