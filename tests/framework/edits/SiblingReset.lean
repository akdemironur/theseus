import Sibling
import ReceiptProfiles
import ReuseReset

/-! Recheck the retained null arm after a sibling selects a different
held target, then prove the revised non-null arm with that target. -/
noncomputable section
namespace Sibling.ResetEdit
open Theseus Framework Logic Logic.Indexed Library OwnerDestroy
open Theseus.Framework.Revalidate OwnerReset OwnerReset.Replay
open Iris Iris.BI
local bi (IProp CppGF)
set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def tape := cpp_receipt% "reset.json"

def Rebuilt (a : Args) : Prop :=
  plan.readBack (plan.capture (world a Pair.editB)) tape.ordinals =
    some (plan.resolve (world a Pair.editB),[]) ∧
  Parent a Pair.editB 3 ∧ plan.resolve (world a Pair.editB) = (prior a).answer

theorem parent (a b : Args) (origin : inputs a) (live : inputs b)
    (neq : Unique.targetOf a.x ≠ Unique.targetOf b.x) :
    (∃ x : Args, Rebuilt x ∧ x = b ∧
      plan.capture (world x Pair.editB) = (prior a).inputs ∧
      ¬ Plan.Matches (world x Pair.editB) (prior a)) ∧
    (Plan.Matches (world a Pair.editB) (prior a) ∧ inputs a) := by
  have finish (x : Args) (support : inputs x) (old : Plan.Checked law (world x Pair.b) (prior x)) :
      Rebuilt x := by
    have current : Plan.Matches (world x Pair.editB) (prior x) := ⟨fixed _ _,rfl,rfl,rfl⟩
    have accepted : Plan.Accepted ReceiptCases.reset (prior x) tape := ⟨by decide,rfl,⟨rfl⟩⟩
    obtain ⟨ran,agrees,_,restored⟩ := old.exchange current accepted support
    have after : Retained x (prior x).answer := restored
    refine ⟨ran,⟨after.apply edited rfl rfl (destructor current),?_⟩,agrees⟩
    intro j n target null γ i order stack vs k args ordinary room
    apply Replace.liftReplacement (y := some (j,n)) support target
    intro h
    refine (Replace.enter edited h target null args ordinary (by omega)).trans ?_
    rw [Replace.revised edited (Source.info "31:5" .void) "30:20" "31:12" "32:5" "32:11" rfl]
    refine (Replace.capture h "30:20" room _ _).trans ?_
    refine (Replace.dropSaved h "31:12" _ _ _).trans ?_
    exact (Replace.assign (u := Replace.localPtr (Unique.targetOf x.x)) h
      (by change "d5" ≠ "this"; decide) (by change "d5" ≠ "d3"; decide)
      "32:5" "32:11" _ _).trans Replace.newExit
  refine' ⟨⟨_,finish _ _ _,_⟩,_⟩
  run_tac exercise "reset.dag.json" ``inputs
  · exact ⟨rfl,rfl,fun stale => neq (congrArg (fun t : Args => Unique.targetOf t.x)
      stale.binds.symm)⟩
  · exact ⟨⟨fixed _ _,rfl,rfl,rfl⟩,origin⟩

#print axioms parent
end Sibling.ResetEdit
end
