import tests.framework.partial.Interaction
import tests.framework.partial.Controls
import tests.framework.AuditParts

/-! Check each route independently at the symbolic operation and the
    three concrete invocations. The controls use the same positive-rank
    stop, without taking a completed operation proof as a premise. -/
noncomputable section
namespace Theseus.Tests.Interaction
open Framework Framework.VC Logic Logic.Indexed Library Library.IntList
open JointPartial JointPartial.Witness
open Iris
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-- The enclosing caller still owes the destructor, after retirement
    of the two local integers in front of it. Check actual actions. -/
theorem callerActions {out : Memory} (spec : Result (populated 7) out receiver input 7) :
    out.actions = [("",.loc other),("",.loc ref),(dtorName,.loc receiver.loc)] := by
  have frame : out.blocks[4]? = some (some (scalar "other" 2 43)) :=
    spec.outside _ (by decide) (filled 7).disjoint
  have loan : out.blocks[3]? = some (some (scalar "key" 0 7)) :=
    spec.outside _ (by decide) (filled 7).outside
  have root : out.blocks[1]? = some (some (receiver.header .live)) := spec.ready.header
  have scopes : out.scopes = [caller] := spec.scopes
  simp only [Memory.actions,scopes,caller,List.filter_cons,frame,loan,receiver,Site.loc,root]
  rfl

theorem lostAction {out : Memory} (spec : Result (populated 7) out receiver input 7) :
    out.actions ≠ [("",.loc other),("",.loc ref)] ∧
    ∀ n ∈ [x,y], ∀ j, n.owns j → out.blocks[j]? = some none := by
  refine ⟨(by rw [callerActions spec]; intro bad; cases bad),?_⟩
  intro n mem j own
  exact spec.released j ⟨n,mem,own⟩

/-- Both endpoints have the correct numeric charge. Only the returned
    one has retired the live receiver temporary. -/
theorem missingLeave (γ : GName) :
    ((D γ).tested afterY).blocks.size = (populated 7).blocks.size + 6 ∧
    ((D γ).returned afterY).blocks.size = (populated 7).blocks.size + 6 ∧
    ¬Result (populated 7) ((D γ).tested afterY) receiver input 7 := by
  have ready : Ready afterY.state.val receiver afterY.rest := (paidStop γ).1.seen.owns.1
  have active := Composed.selfSlot (a := ref) (j := 5) ready
  have live : ((D γ).tested afterY).blocks[(populated 7).blocks.size]? =
      some (some (Method.self cls receiver.loc)) := active.present
  refine ⟨rfl,rfl,?_⟩
  intro bad
  have hole := bad.locals (populated 7).blocks.size (Nat.le_refl _) (show 14 < 20 by decide)
  cases hole.symm.trans live

/-- A single owner fragment is insufficient to retire a live pointer. -/
theorem missingCell {m : Memory} {a : Addr} {s : Site} {xs : List Node} {j : Nat}
    (ready : Ready m s xs) :
    ¬Covers (active m s a j) [(ownerKey m.blocks.size,.owner .auto (.ptr (.record cls)) 1)]
      (fun r => r = m.blocks.size) := by
  intro bad
  have present := Composed.selfSlot (a := a) (j := j) ready
  have member := bad _ _ (.element present) rfl
  simp [cellKey,ownerKey] at member

theorem unpaid (γ : GName) :
    (D γ).plan.rank afterY = 1 ∧
    ((D γ).tested afterY).blocks.size ≠ ((D γ).store afterY).blocks.size ∧
    ¬Whole γ (populated 7) input 7 5 [z] := by
  obtain ⟨_,rank,guard⟩ := paidStop γ
  refine ⟨rank,by omega,?_⟩
  rintro ⟨out,spec,price,_⟩
  have exactPrice : out.blocks.size = (populated 7).blocks.size + 6 := spec.size
  omega

#print axioms callerActions
#print axioms lostAction
#print axioms missingLeave
#print axioms missingCell
#print axioms unpaid

open Lean Meta Framework.JointLoop.Model

set_option maxHeartbeats 18000000 in
run_meta do
  let env ← getEnv
  let manual := [``explicitLoop,``Manual.run,``Manual.enterTest,``Plan.run,
    ``Separate.Partial.byHandCost,``Separate.Partial.byHandOwn,``SeparateLoop.Resources.history]
  let joint := [``derivedLoop,``Laws.atTest,``Laws.advance,``Laws.stop,``Prefix.advance,
    ``chargeMove,``chargeStop]
  let hand := [``Hand.finish,``JointPartial.leave]
  let composed := [``Composed.finish,``Composed.release,``Composed.issue,``Composed.collect,
    ``Composed.selfSlot,``LifetimeGrowth.IndexedCut.bind,``LifetimeGrowth.IndexedCut.frame,
    ``LifetimeComposition.Retained.thenKeep,``Laws.cleanup,``JointPartial.endpoint]
  let shared := [``execute,``JointPartial.laws,``JointPartial.enter,``JointPartial.bodyPath,
    ``JointPartial.guardPath,``JointDrain.exchange,``Method.leave_padded]
  let old := [``JointPartial.drainUntil,``Laws.rule,``Manual.untilKey,``Manual.three,
    `Theseus.Tests.Explicit,`Theseus.Tests.Separate.Cases,``Separate.Partial.realize,
    ``Separate.Partial.joint,``Separate.Partial.independent,``Separate.Partial.handCost,
    ``Separate.Partial.handOwnership,``SeparateLoop.Run.rule,``SeparateLoop.combine,
    ``SeparateLoop.inferCosts,``SeparateLoop.inferResources,``Initial.invoke,``Initial.whole,
    ``partialRun,``completeRun,``emptyRun,``firstJoint,``secondJoint,``paidStop]
  let routes := [(``direct,`Theseus.Tests.Interaction.Direct,false,false),
    (``inferredLoop,`Theseus.Tests.Interaction.InferredLoop,true,false),
    (``composedCleanup,`Theseus.Tests.Interaction.ComposedCleanup,false,true),
    (``both,`Theseus.Tests.Interaction.Both,true,true)]
  let roots := routes.flatMap fun (op,family,_,_) =>
    [op,family ++ `partialCase,family ++ `completeCase,family ++ `emptyCase]
  checkPass env [``explicitLoop] (old ++ joint ++ hand ++ composed) manual
  checkPass env [``derivedLoop] (old ++ manual ++ hand ++ composed) joint
  checkPass env [``Hand.finish] (old ++ manual ++ joint ++ composed) hand
  checkPass env [``Composed.finish] (old ++ manual ++ joint ++ hand) composed
  for (op,family,usesJoint,usesCuts) in routes do
    let required := shared ++ (if usesJoint then joint else manual) ++
      (if usesCuts then composed else hand)
    let blocked := old ++ (if usesJoint then manual else joint) ++
      (if usesCuts then hand else composed)
    for (root,reference) in [(op,``Separate.Partial.joint),(family ++ `partialCase,``partialRun),
        (family ++ `completeCase,``completeRun),(family ++ `emptyCase,``emptyRun)] do
      let actual := (← getConstInfo root).type
      let expected := (← getConstInfo reference).type
      unless actual == expected && (← isDefEq actual expected) do
        throwError "different endpoint at {root} from {reference}"
      if root == op then
        checkPass env [root] (blocked ++ roots.erase root ++ [`Theseus.Tests.JointPartial.Witness])
          (``invoke :: required)
      else
        checkPass env [root] (blocked ++ roots.erase root ++ [``invoke])
          ([``whole,if reference == ``emptyRun then ``Witness.empty else ``filled] ++ required)
  checkParts env [`tests.framework.partial.InteractionCleanup,`tests.framework.partial.Interaction]
    old (roots ++ joint ++ manual ++ hand ++ composed)
  checkPass env [``missingLeave,``missingCell,``unpaid,``lostAction] (roots ++ [``execute])
    [``callerActions,``paidStop,``Composed.selfSlot,``Result.released,``Result.locals,``Result.size]

end Theseus.Tests.Interaction
