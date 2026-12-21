import tests.framework.KernelDeps
import tests.framework.PhysicalCalls
import tests.framework.PhysicalControls
import tests.framework.PhysicalPrefix

namespace Theseus.Tests.PhysicalAudit
open Lean Framework Framework.Physical
set_option maxHeartbeats 6000000

#print axioms Edits.frame
#print axioms Edits.support
#print axioms agrees
#print axioms Table.Matches.cost
#print axioms Checked.seen
#print axioms Checked.advance
#print axioms Checked.stop
#print axioms PhysicalSearch.imported
#print axioms PhysicalSearch.nonempty
#print axioms PhysicalSearch.advance
#print axioms PhysicalDrain.verified
#print axioms PhysicalDrain.finalTest
#print axioms PhysicalDrain.advance
#print axioms PhysicalPartial.verified
#print axioms PhysicalPartial.cost
#print axioms PhysicalPartial.paidStop
#print axioms PhysicalPartial.keySurvives
#print axioms PhysicalControls.overlap
#print axioms PhysicalControls.wrongCost
#print axioms PhysicalControls.wrongEndpoint
#print axioms PhysicalControls.wrongGuard
#print axioms PhysicalControls.unpaid
#print axioms PhysicalControls.wrongRead
#print axioms PhysicalControls.staleGeneration
#print axioms PhysicalControls.aliasedWrite
#print axioms PhysicalControls.otherIndex
#print axioms PhysicalControls.reclaimed
#print axioms PhysicalControls.scanReads
#print axioms PhysicalControls.scanShell
#print axioms PhysicalControls.drainShell
#print axioms Table.Matches.last
#print axioms Table.Matches.next
#print axioms Accumulated.extend
#print axioms Summary.protect
#print axioms Physical.Checked.walk
#print axioms Physical.Checked.rule

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [``JointSearch.invoke,``JointDrain.clear,``JointPartial.drainUntil,
    ``JointLoop.Model.Laws.rule,``JointLoop.Model.Laws.atTest,
    `Theseus.Tests.Separate,`Theseus.Tests.JointPartial.Witness]
  let common := [``Physical.Checked.rule,``Physical.Checked.walk,``Accumulated.extend,
    ``Table.Matches.next,``Table.Matches.last,``Table.Matches.cost,
    ``Edits.frame,``JointLoop.Model.Laws.advance,``JointLoop.Model.Laws.stop,
    ``JointLoop.Model.Prefix.advance,``JointLoop.Model.Laws.cleanup]
  checkPass env [``JointSearch.inferred] banned
    ([``PhysicalSearch.verified,``PhysicalSearch.move,``PhysicalSearch.matchesPlan,
      ``JointSearch.leave] ++ common)
  checkPass env [``JointDrain.inferred] banned
    ([``PhysicalDrain.verified,``PhysicalDrain.consumeEdits,``PhysicalDrain.matchesPlan,
      ``JointDrain.effect,``JointDrain.leave] ++ common)
  checkPass env [``JointPartial.inferred] banned
    ([``PhysicalPartial.verified,``PhysicalPartial.comparison,``PhysicalPartial.matchesPlan,
      ``PhysicalDrain.consumeEdits,``JointPartial.endpoint,``JointPartial.leave] ++ common)

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let banned := [``JointPartial.Witness.Initial.whole,``JointPartial.Witness.Initial.invoke,
    ``JointPartial.drainUntil,``JointLoop.Model.Laws.atTest,``JointLoop.Model.Laws.rule]
  checkPass env [``PhysicalPartial.three] banned
    [``PhysicalPartial.whole,``PhysicalPartial.outside,``PhysicalPartial.compile,
      ``PhysicalPartial.unchanged,``Summary.protect,``Frame.kept,``Physical.Checked.walk,
      ``JointPartial.endpoint,``JointPartial.enter,``JointPartial.leave]
  checkPass env [``PhysicalPartial.compile]
    (banned ++ [``JointPartial.endpoint,``Physical.Checked,``JointPartial.laws,
      ``JointPartial.cost,``JointLoop.Model.cost,``PhysicalPartial.cost])
    [``Table.script,``PhysicalPartial.table,``PhysicalDrain.consume,``writes,``released,``spent]
  checkPass env [``PhysicalSearch.advance] banned
    [``Physical.Checked.advance,``Table.Matches.balance,``Frame.protect]
  checkPass env [``PhysicalDrain.finalTest] banned
    [``Physical.Checked.stop,``Table.Matches.stop]
  checkPass env [``PhysicalPartial.keySurvives] banned
    [``Physical.Checked.advance,``Frame.protect]

end Theseus.Tests.PhysicalAudit
