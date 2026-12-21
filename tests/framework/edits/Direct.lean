import tests.framework.JointLoop
import tests.framework.partial.Controls
import LinkedShift
import ReuseChecks

/-! Direct controls for the shared records. The shift controls are
LinkedShift.advance and LinkedShift.destroy. The two edited reads
use the specialized revalidation conditions. -/
noncomputable section
namespace Theseus.Tests
open Framework Framework.VC Logic Logic.Indexed Library Iris
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

namespace JointSearch
open Library.Search Applications.Seek

theorem directHit {p : Program} {w : Window D} {m : Memory} {F : Nat → Memory}
    {xs : List Int} (γ : GName) (ops : Operations p w locs .object m F)
    (P : Assertion) (link : Header.Linked library p) (i count : Nat)
    (live : (model ops P).Live ⟨i,w.key::xs,count⟩) :
    let z : Mark := ⟨i,w.key::xs,count⟩
    let M := model ops P
    M.Stop γ (site link) z (M.store z) (M.tested z) ∧
      (M.tested z).blocks.size = (M.store z).blocks.size + 3 := by
  intro z M
  have old := stopNonempty (γ := γ) (xs := xs) ops P link i count live
  exact ⟨old.2.1,old.2.2.1⟩

end JointSearch

namespace JointDrain
open Library.IntList Applications.Nodes

theorem directRemoval {p : Program} {m : Memory} {s : Site} {xs : List Node}
    {phase : Phase} (γ : GName) (link : Header.Linked library p)
    (ok : phase = .live ∨ phase = .destroying)
    {z t : Mark m} {u v w : Memory}
    (edge : (model γ m s xs phase).plan.Advanced z u v t w) :
    let M := model γ m s xs phase
    w.blocks.size + t.rest.length = u.blocks.size + z.rest.length ∧
    (∀ n, z.rest = n::t.rest → ∀ j, n.owns j → (M.publicStore t).blocks[j]? = some none) ∧
    (∀ j, j < m.blocks.size → w.blocks[j]? = (M.publicStore t).blocks[j]?) := by
  intro M
  have fact := (laws link ok).advance edge
  have paid := fact.charge.balance
  simp only [JointLoop.Model.slots,cost] at paid
  exact ⟨paid,fact.ownership.change.gone,fact.ownership.new⟩

end JointDrain

namespace JointPartial.Witness
open Library.IntList

/-- The two steps have equal numeric increments and distinct deletions.
The second guard consumes the first fact's live output. The final guard
spends one slot with a survivor, including its old storage. -/
theorem directWalk (γ : GName) :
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
  have f := firstJoint γ
  have g := secondJoint γ
  have stop := (paidStop γ).1
  have owns : ∀ n : Node, n.owns n.root := fun n => ⟨Nat.le_refl _,Nat.le_add_right _ _⟩
  have gone := f.ownership.change.gone x rfl _ (owns x)
  refine ⟨f.charge.balance,g.charge.balance,g.ownership.change.staysDead _ gone,?_,?_,
    stop.paid,rfl⟩
  · fail_if_success exact f.ownership.change.gone y rfl _ (owns y)
    exact g.ownership.change.gone y rfl _ (owns y)
  · exact (stop.old z.root (by change z.root < (populated 7).blocks.size; decide)).trans
      ((g.ownership.change.kept z (.head _) _ (owns z)).trans
        (f.ownership.change.kept z (.tail _ (.head _)) _ (owns z)))

end JointPartial.Witness

end Theseus.Tests

namespace Direct
open Theseus Theseus.Logic Theseus.Logic.Indexed Theseus.Framework Theseus.Framework.Revalidate

namespace A
open Count Count.Replay

theorem missCase (args : Args) (ready : Ready args) :
    plan.resolve (world args Pair.editA) = (prior args).answer ∧
    Miss args (plan.resolve (world args Pair.editA)) := by
  have old : Plan.Checked law (world args Pair.a) (prior args) := by
    refine ⟨fixed _ _,rfl,rfl,rfl,rfl,⟨⟨rfl,rfl⟩,rfl,rfl,rfl⟩,?_⟩
    intro facts
    have r : Ready args := facts
    refine Miss.mk ⟨rfl,rfl,rfl⟩ rfl ?_ (r.cursor.progress r.more)
      (r.count.afterMove args.c args.i) (r.bounds.skipped r.more) r.cursor.missFrame
    intro ne p other
    refine sequence (mid := args.m) ?_ (r.cursor.enter.advance r.more)
    exact choose (r.input.enter.compare (r.cursor.enter.read r.more r.input.enter)) (no ne) skip
  obtain ⟨same,_,after⟩ := old.reconstruct ⟨fixed _ _,rfl,rfl,rfl⟩ ready
  exact ⟨same,after⟩

end A

namespace B
open OwnerReset OwnerReset.Replay OwnerDestroy

theorem dispatch (args : Args) (mode : Theseus.Policy) (obj : Value)
    (k : Code) (vs : Stack) (next : State) :
    plan.resolve (world args Pair.editB) = (prior args).answer ∧
    (Step Pair.b mode (.live (.destroy dropB.call.key obj :: k) vs args.m) next ↔
     Step Pair.editB mode (.live (.destroy dropB.call.key obj :: k) vs args.m) next) := by
  have now : Plan.Matches (world args Pair.editB) (prior args) := ⟨fixed _ _,rfl,rfl,rfl⟩
  have same : plan.capture (world args Pair.editB) = plan.capture (world args Pair.b) := now.reads
  have current := destructor now
  exact ⟨plan.coverage same,ShiftTest.mapB.source.destroyStep current mode obj k vs args.m next⟩

theorem teardown (args : Args) (support : inputs args) :
    Transfer args Pair.editB none 7 (word args.m) ∧
    plan.resolve (world args Pair.editB) = (prior args).answer := by
  have bothArms := parent args support
  exact ⟨bothArms.2.1.1,bothArms.2.2⟩

theorem rejectReplay (args : Args) : ¬Plan.Matches (world args Pair.Rejection.leaky) (prior args) :=
  (deletedBody args).2.1

end B

theorem rejectMap : ¬ Transport.Realization ShiftTest.b.action Pair.Rejection.leaky Pair.ab
    ShiftTest.destroy := (OwnerReset.Replay.deletedBody OwnerReset.Replay.actual).2.2

end Direct

#print axioms Theseus.Tests.JointSearch.directHit
#print axioms Theseus.Tests.JointDrain.directRemoval
#print axioms Theseus.Tests.JointPartial.Witness.directWalk
#print axioms LinkedShift.advance
#print axioms LinkedShift.destroy
#print axioms Direct.A.missCase
#print axioms Direct.B.dispatch
#print axioms Direct.B.teardown
#print axioms Direct.B.rejectReplay
#print axioms Direct.rejectMap
