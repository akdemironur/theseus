import Theseus.Framework.JointAgreement
import tests.framework.AuditParts
import tests.framework.partial.Separate
import tests.framework.partial.Controls
import tests.framework.PhysicalCalls
import tests.framework.PhysicalPrefix
import tests.framework.PhysicalControls

/-! Compare the independently compiled traversal routes and the exact
    local transitions. No witness enters an open operation proof. -/
noncomputable section
namespace Theseus.Tests.JointAudit
open Framework Framework.JointLoop.Model Logic Logic.Indexed Library Iris
open JointPartial.Witness
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

/-- Every certified ownership endpoint of the first paid step is the
    original second cursor, even with independently supplied memories. -/
theorem firstOnly {γ : GName} {u v w : Memory} {t : Here}
    (own : (D γ).Ownership γ before u v t w) :
    u = (D γ).store before ∧ v = (D γ).tested before ∧ t = afterX ∧
    w = (D γ).store afterX := by
  obtain ⟨a,b,c,d⟩ := (firstJoint γ).charge.agrees own
  exact ⟨a.symm,b.symm,c.symm,d.symm⟩

theorem wrongEndpoint (γ : GName) (u v w : Memory) :
    ¬(D γ).Ownership γ before u v afterY w := by
  intro h
  have eq : (1 : Nat) = 2 := congrArg (fun t : Here => t.rest.length) (firstOnly h).2.2.1
  omega

/-- Starting from the live cursor after the second deletion, rule out
    every further advance and identify its one paid final test. -/
theorem finalOnly (γ : GName) :
    (D γ).Stop γ JointPartial.site afterY ((D γ).store afterY) ((D γ).tested afterY) ∧
    ((D γ).tested afterY).blocks.size = ((D γ).store afterY).blocks.size + 1 ∧
    ∀ v t w, ¬(D γ).plan.Advanced afterY ((D γ).store afterY) v t w := by
  have lo : (D γ).Laws γ JointPartial.site := JointPartial.laws
  have no : (D γ).plan.Seen afterY ((D γ).store afterY) false ((D γ).tested afterY) :=
    ⟨(secondJoint γ).remaining,rfl,rfl⟩
  rcases lo.splitAt no.toLive with ⟨v,stop,terminal⟩ | ⟨_,_,_,_,cant,_⟩
  · have eq := (sameTest (D := D γ) stop.seen no).2.2
    subst v
    exact ⟨stop,stop.paid,terminal⟩
  · exact (cant _ no).elim

structure Routes (claim : Prop) : Prop where
  joint : claim
  separate : claim
  manualCost : claim
  manualOwnership : claim
  physical : claim

section
open Applications.Nodes
variable {p : Program}

-- Apply the physical and joint operations directly to the same target
-- as the separate cost and ownership runs, including both ablations.
theorem scanTable :
    Routes (Separate.Scan.Target p) :=
  ⟨JointSearch.invoke, Separate.Scan.independent, Separate.Scan.handCost,
    Separate.Scan.handOwnership, JointSearch.inferred⟩

theorem drainTable (link : Header.Linked IntList.library p) :
    Routes (Offers p .clear) :=
  ⟨JointDrain.clear link, Separate.Drain.independent link, Separate.Drain.handCost link,
    Separate.Drain.handOwnership link, JointDrain.inferred link⟩

theorem partialTable :
    Routes Separate.Partial.Target :=
  ⟨JointPartial.drainUntil, Separate.Partial.independent, Separate.Partial.handCost,
    Separate.Partial.handOwnership, JointPartial.inferred⟩

end

#print axioms Move.unique
#print axioms sameTest
#print axioms Charge.agrees
#print axioms Laws.splitAt
#print axioms Laws.advance
#print axioms Laws.stop
#print axioms Laws.atTest
#print axioms Laws.cleanup
#print axioms Laws.rule
#print axioms firstOnly
#print axioms wrongEndpoint
#print axioms finalOnly
#print axioms scanTable
#print axioms drainTable
#print axioms partialTable

open Lean

run_meta do
  let env ← getEnv
  let direct := [``JointSearch.invoke,``JointDrain.clear,``JointPartial.drainUntil]
  let inferred := [``JointSearch.inferred,``JointDrain.inferred,``JointPartial.inferred]
  let hidden := [`Theseus.Tests.JointPartial.Witness,`Theseus.Tests.PhysicalControls]
  let combined := [``Laws.rule,``Laws.atTest]
  let common := [``Laws.continueFrom,``Laws.advance,``Laws.stop,``Laws.cleanup,``Prefix.advance,``chargeMove,``chargeStop]
  let separate := [`Theseus.Tests.Separate,`Theseus.Framework.SeparateLoop]
  let walk := [``Physical.Checked.rule,``Physical.Checked.walk]
  let localProofs := [
    [``JointSearch.laws,``JointSearch.leave,``JointSearch.agrees],
    [``JointDrain.laws,``JointDrain.exchange,``JointDrain.effect,``JointDrain.leave],
    [``JointPartial.laws,``JointPartial.guardPath,``JointPartial.bodyPath,``JointPartial.endpoint,
     ``JointPartial.enter,``JointPartial.leave,``JointPartial.program]]
  for i in [:3] do
    checkPass env [direct[i]!] (hidden ++ inferred ++ separate ++ walk ++ direct.erase direct[i]!)
      (combined ++ common ++ localProofs[i]!)
    checkPass env [inferred[i]!] (hidden ++ direct ++ separate ++ combined ++ inferred.erase inferred[i]!)
      (walk ++ common ++ localProofs[i]!)
  -- Check each ablation separately. A union could hide a missing dependency
  -- in one of the three operations behind a dependency in another.
  let num := ``SeparateLoop.inferCosts
  let own := ``SeparateLoop.inferResources
  let excluded := hidden ++ direct ++ inferred ++ combined ++ walk ++
    [``Laws.advance,``Laws.stop,``chargeMove,``chargeStop,``Prefix.advance]
  for family in [`Theseus.Tests.Separate.Scan, `Theseus.Tests.Separate.Drain,
                 `Theseus.Tests.Separate.Partial] do
    let manualNum := family ++ `byHandCost
    let manualOwn := family ++ `byHandOwn
    let base := [``SeparateLoop.Run.rule,``SeparateLoop.Costs.execute,
                 ``SeparateLoop.Resources.history, family ++ `realize]
    let branches := [family ++ `independent, family ++ `handCost, family ++ `handOwnership]
    for (root,used,banned) in [(family ++ `independent,[num,own],[manualNum,manualOwn]),
                               (family ++ `handCost,[manualNum,own],[num,manualOwn]),
                               (family ++ `handOwnership,[num,manualOwn],[manualNum,own])] do
      checkPass env [root] (excluded ++ banned ++ branches.erase root) (base ++ used)
  checkPass env [``firstOnly,``wrongEndpoint] [``incompatible,``paidStop]
    [``Charge.agrees,``Move.unique,``firstJoint]
  checkPass env [``finalOnly] [``paidStop,``extraGuardRejected] [``Laws.splitAt,``secondJoint]
  for root in [``partialRun,``completeRun,``emptyRun] do
    checkPass env [root] (direct ++ inferred ++ separate ++ walk)
      [``Initial.whole,``Laws.atTest,``Laws.cleanup,``JointPartial.endpoint]
  checkPass env [``Initial.invoke] (inferred ++ separate ++ walk) [``JointPartial.drainUntil]

set_option maxHeartbeats 16000000 in
run_meta do
  checkParts (← getEnv) [`Theseus.Framework.JointLoop, `Theseus.Framework.JointAgreement,
    `Theseus.Framework.SeparateLoop, `Theseus.Framework.Physical, `Theseus.Framework.PhysicalWalk,
    `tests.framework.JointLoop, `tests.framework.JointDrain, `tests.framework.partial.Library,
    `tests.framework.partial.Local, `tests.framework.partial.Model, `tests.framework.partial.Check,
    `tests.framework.partial.Witness, `tests.framework.partial.Controls, `tests.framework.partial.Separate,
    `tests.framework.PhysicalSearch, `tests.framework.PhysicalDrain, `tests.framework.PhysicalPartial,
    `tests.framework.PhysicalCalls, `tests.framework.PhysicalPrefix, `tests.framework.PhysicalControls]
    [] [``Initial.issue,``staleRejected,``incompatible,``matched,``extraGuardRejected,
      ``lostSuffixRejected,``missingSupport,``PhysicalPartial.three,``Separate.Cases.three]

end Theseus.Tests.JointAudit
