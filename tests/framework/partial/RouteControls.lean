import tests.framework.partial.Manual
import tests.framework.partial.Explicit
import tests.framework.partial.Controls
import tests.framework.AuditParts

/-! Both comparison arms have the same public types. Refute individual
    manual verification conditions on an actual first deletion. -/
noncomputable section
namespace Theseus.Tests.RouteControls
open Framework Framework.VC Logic Logic.Indexed Iris JointPartial.Witness

def plan (γ : GName) := Manual.manual (D γ) before
def stalled (γ : GName) := { plan γ with rank := fun _ => 0 }
def frozen (γ : GName) :=
  { plan γ with valid := fun t m => (plan γ).valid t m ∧ t.paid = 0 }

def progress (P : Plan Here (List Library.IntList.Node)) :=
  ∀ a u v b w, P.Advanced a u v b w → P.rank b < P.rank a

def preservation (P : Plan Here (List Library.IntList.Node)) :=
  ∀ a u v b w, P.Advanced a u v b w → P.valid b w

theorem first (γ : GName) :
    (plan γ).Advanced before ((D γ).store before) ((D γ).tested before) afterX ((D γ).store afterX) := by
  have step := (firstJoint γ).charge.seen
  exact ⟨⟨⟨⟨step.holds,.nil⟩,step.owns,step.room⟩,step.checked⟩,step.change⟩

theorem stalledRejected (γ : GName) : ¬progress (stalled γ) := by
  intro all
  have firstStep := first γ
  have bad := all before ((D γ).store before) ((D γ).tested before) afterX ((D γ).store afterX)
    ⟨⟨⟨firstStep.holds,firstStep.owns,firstStep.room⟩,firstStep.checked⟩,firstStep.change⟩
  exact Nat.lt_irrefl 0 bad

theorem frozenRejected (γ : GName) : ¬preservation (frozen γ) := by
  intro all
  have firstStep := first γ
  have bad := all before ((D γ).store before) ((D γ).tested before) afterX ((D γ).store afterX)
    ⟨⟨⟨⟨firstStep.holds,rfl⟩,firstStep.owns,firstStep.room⟩,firstStep.checked⟩,firstStep.change⟩
  exact (by decide : 2 ≠ 0) bad.2

theorem repaired (γ : GName) : progress (plan γ) ∧ preservation (plan γ) := by
  have lo : (D γ).Laws γ JointPartial.site := JointPartial.laws
  constructor
  · intro a u v b w edge
    have move : (D γ).Move a b := edge.change.1
    cases move
    exact Nat.lt_succ_self _
  · intro a u v b w edge
    exact ⟨⟨lo.inv a b (Manual.localLive edge.toLive) edge.change.1,edge.change.2⟩,
      edge.holds.2.snoc (Manual.primitive edge)⟩

#print axioms first
#print axioms stalledRejected
#print axioms frozenRejected
#print axioms repaired

open Lean Meta
set_option maxHeartbeats 8000000 in
run_meta do
  let env ← getEnv
  let pairs := [(``Manual.scan,``Explicit.scan,``Separate.Scan.independent),
    (``Manual.clear,``Explicit.clear,``Separate.Drain.independent),
    (``Manual.untilKey,``Explicit.untilKey,``Separate.Partial.independent),
    (``Manual.three,``Explicit.three,``Separate.Cases.three)]
  for (a,b,c) in pairs do
    let expected := (← getConstInfo c).type
    for n in [a,b] do
      let actual := (← getConstInfo n).type
      unless actual == expected && (← isDefEq actual expected) do
        throwError "different type at {n} from {c}"
  checkParts env [`tests.framework.partial.Manual,`tests.framework.partial.Explicit]
    [] [``Plan.run,``Manual.enterTest,``Manual.three,``Explicit.three,``SeparateLoop.combine]
  checkPass env [``stalledRejected,``frozenRejected] [``Manual.run,``Explicit.three]
    [``firstJoint,``Manual.manual]
  checkPass env [``repaired] [``Manual.run,``firstJoint] [``JointPartial.laws,``Manual.primitive]

end Theseus.Tests.RouteControls
