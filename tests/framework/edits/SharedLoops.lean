import Theseus.Framework.Dependencies
import tests.framework.JointLoop
import tests.framework.partial.Controls
import tests.framework.KernelDeps

/-! Three uses of the occurrence-indexed effect record. The producers consume
only local laws and edges at the selected statement. -/
noncomputable section
namespace Theseus.Tests
open Framework Framework.VC Logic Logic.Indexed Library Iris
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JointSearch
open Library.Search Applications.Seek

theorem sharedHit {p : Program} {w : Window D} {m : Memory} {F : Nat → Memory}
    {xs : List Int} (γ : GName) (ops : Operations p w locs .object m F)
    (P : Assertion) (link : Header.Linked library p) (i count : Nat)
    (live : (model ops P).Live ⟨i,w.key::xs,count⟩) :
    let z : Mark := ⟨i,w.key::xs,count⟩
    let M := model ops P
    M.Stop γ (site link) z (M.store z) (M.tested z) ∧
      (M.tested z).blocks.size = (M.store z).blocks.size + 3 := by
  intro z M
  have no : (M.turn z).flag = false := by
    simp [M,z,model,JointLoop.Model.turn,JointLoop.Decision.flag]
  have seen : M.plan.Seen z (M.store z) false (M.tested z) := ⟨live,no,rfl⟩
  have fact := Dependencies.stop ``method (laws (γ := γ) ops P link) seen
  have fee : M.slots z = 3 := by
    change (model ops P).cost i (w.key::xs) = 3
    rw [agrees]
    simp [tests]
  exact ⟨fact.stopped,by rw [fact.stopped.paid,fee]⟩

end JointSearch

namespace JointDrain
open Library.IntList Applications.Nodes

theorem sharedRemoval {p : Program} {m : Memory} {s : Site} {xs : List Node}
    {phase : Phase} (γ : GName) (link : Header.Linked library p)
    (ok : phase = .live ∨ phase = .destroying)
    {z t : Mark m} {u v w : Memory}
    (edge : (model γ m s xs phase).plan.Advanced z u v t w) :
    let M := model γ m s xs phase
    w.blocks.size + t.rest.length = u.blocks.size + z.rest.length ∧
    (∀ n, z.rest = n::t.rest → ∀ j, n.owns j → (M.publicStore t).blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → w.blocks[j]? = (M.publicStore t).blocks[j]?) := by
  intro M
  have fact := Dependencies.advance ``clearDecl (laws link ok) edge
  have paid := fact.charge.balance
  simp only [JointLoop.Model.slots,cost] at paid
  exact ⟨paid,fact.ownership.change.gone,fact.ownership.new⟩

end JointDrain

namespace JointPartial.Witness
open Library.IntList

/-- The two steps have equal numeric increments and distinct deletions.
The second guard consumes the first fact's live output. The final guard
spends one slot with a survivor, including its old storage. -/
theorem sharedWalk (γ : GName) :
    let M := D γ
    (M.store afterX).blocks.size + M.slots afterX =
      (M.store before).blocks.size + M.slots before ∧
    (M.store afterY).blocks.size + M.slots afterY =
      (M.store afterX).blocks.size + M.slots afterX ∧
    (M.publicStore afterY).blocks[x.root]? = some none ∧
    (M.publicStore afterY).blocks[y.root]? = some none ∧
    (M.tested afterY).blocks[z.root]? = (M.publicStore before).blocks[z.root]? ∧
    (M.tested afterY).blocks.size = (M.store afterY).blocks.size + 1 ∧
    M.plan.rank afterY = 1 := by
  intro M
  have h := filled 7
  have init : M.Live before := start h.ready h.guard h.outside h.keySlot h.room
  have lo : M.Laws γ site := laws
  have a : M.plan.Advanced before (M.store before) (M.tested before) afterX
      (M.store afterX) := ⟨⟨init,rfl,rfl⟩,.step (g := 1) (b := 1) rfl,rfl⟩
  have f := Dependencies.advance ``drainDecl lo a
  have b : M.plan.Advanced afterX (M.store afterX) (M.tested afterX) afterY
      (M.store afterY) := ⟨⟨f.remaining,rfl,rfl⟩,.step (g := 1) (b := 1) rfl,rfl⟩
  have g := Dependencies.advance ``drainDecl lo b
  have last : M.plan.Seen afterY (M.store afterY) false (M.tested afterY) :=
    ⟨g.remaining,rfl,rfl⟩
  have stop := Dependencies.stop ``drainDecl lo last
  have owns : ∀ n : Node, n.owns n.root := fun n => ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  have gone := f.ownership.change.gone x rfl _ (owns x)
  refine ⟨f.charge.balance,g.charge.balance,g.ownership.change.staysDead _ gone,?_,?_,
    stop.stopped.paid,rfl⟩
  · fail_if_success exact f.ownership.change.gone y rfl _ (owns y)
    exact g.ownership.change.gone y rfl _ (owns y)
  · exact (stop.stopped.old z.root (by change z.root < (populated 7).blocks.size; decide)).trans
      ((g.ownership.change.kept z (.head _) _ (owns z)).trans
        (f.ownership.change.kept z (.tail _ (.head _)) _ (owns z)))

end JointPartial.Witness

#print axioms JointSearch.sharedHit
#print axioms JointDrain.sharedRemoval
#print axioms JointPartial.Witness.sharedWalk

open Lean Framework.Dependencies
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  checkPass env [``JointSearch.sharedHit] [``JointSearch.stopNonempty]
    [``Dependencies.stop,``Fact.stopped,``JointSearch.laws]
  checkPass env [``JointDrain.sharedRemoval] []
    [``Dependencies.advance,``Fact.charge,``Fact.ownership,``JointDrain.laws]
  checkPass env [``JointPartial.Witness.sharedWalk]
    [``JointPartial.Witness.firstJoint,``JointPartial.Witness.secondJoint,``JointPartial.Witness.paidStop]
    [``Dependencies.advance,``Dependencies.stop,``Fact.remaining,``Fact.charge,``Fact.ownership,
     ``Fact.stopped,``JointPartial.laws]

end Theseus.Tests
