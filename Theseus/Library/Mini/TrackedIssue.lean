import Theseus.Library.Mini.TrackedCreate
import Theseus.Library.Mini.TrackedRule
import Theseus.Library.Mini.TrackedAbort

/-! Publish the three new live blocks only on success. In the failure
case all five slots are retired before issuing the exception tickets. -/
noncomputable section
namespace Theseus.Library.Mini.Tracked.Build
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {m : Memory} {q : Plan} {f : Build} {b : Budget}

theorem new_slots (f : Build) {j : Nat} (lo : f.m.blocks.size + 3 ≤ j)
    (hi : j < f.allocated.blocks.size) : f.allocated.blocks[j]? = some none := by
  rw [extent] at hi
  simp only [allocated,Object.holes,blocks,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem allocated_at (nz : f.x.root ≠ 0) (rt : f.m.constantFloor = none) :
    ItemAt f.allocated.enter f.q f.x :=
  (ready nz rt).transport (fun _ _ _ => rfl) rt

theorem read (live : PlanLayout m q) :
    heap γ m.enter ∗ budget γ q b ⊢ ⌜PlanAt m q b⌝ := by
  have here := live.transport (out := m.enter) (fun _ _ _ => rfl) live.direct.runtime
  refine (budget.read here).trans ?_
  iintro %plan
  ipureintro
  exact plan.transport (fun _ _ _ => rfl) live.direct.runtime

theorem issue (plan : PlanAt f.m f.q b) :
    heap γ f.m.enter ⊢ |==> (heap γ f.allocated.enter ∗ item γ f.q f.x) := by
  have after := allocated_at (positive plan) plan.destroyed.runtime
  refine Batch.issue (itemBatch.unique f.q f.x) (fun _ _ => itemBatch.valid after) ?_ ?_
  · intro k e ok mem
    obtain ⟨_,hb⟩ := ok.present
    have lt : k.1 < f.m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).choose
    exact Nat.not_lt_of_ge (itemBatch.member mem).1 lt
  · intro k e ok
    obtain ⟨_,hb⟩ := ok.present
    exact ok.transport (f.earlier _ (Array.getElem?_eq_some_iff.mp hb).choose) plan.destroyed.runtime

theorem publish_direct (plan : PlanAt f.m f.q b) :
    heap γ f.m.enter ∗ budget γ f.q b ⊢ |==> (heap γ f.allocated.enter ∗
      created γ concrete concretePlan f.m f.q f.value b (.value (.ptr f.x.loc)) f.allocated.enter []) := by
  have facts : Created f.m f.allocated.enter f.q :=
    ⟨rfl,f.extent,fun _ => f.new_slots,fun j lt _ => f.earlier j lt⟩
  have atPlan := plan_preserved plan
  have own : concrete.own = item := rfl
  dsimp only [created]
  rw [own,show concretePlan.own = budget from rfl,show fresh f.m f.value = f.x from rfl]
  iintro ⟨W,B⟩
  imod issue plan $$ W with ⟨W,T⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,(allocated_at (positive plan) plan.destroyed.runtime).layout,atPlan.layout,facts⟩

theorem publish_copy (plan : PlanAt f.m f.q b) :
    heap γ f.m.enter ∗ budget γ f.q b ⊢ |==> (heap γ (f.adjusted b).allocated.enter ∗
      created γ concrete concretePlan f.m f.q f.value (b.spend .copy)
        (.value (.ptr f.x.loc)) (f.adjusted b).allocated.enter []) := by
  obtain ⟨after,elem,extent',keep⟩ := copy_post plan
  obtain ⟨charged,changes⟩ := Charge.update .copy plan
  have atPlan : PlanAt (f.adjusted b).m.enter f.q (b.spend .copy) :=
    charged.transport (fun _ _ _ => rfl) charged.destroyed.runtime
  have before : PlanAt f.m.enter f.q b := plan.transport (fun _ _ _ => rfl) plan.destroyed.runtime
  have ch : (f.adjusted b).m.blocks.size = f.m.blocks.size := changes.size
  have facts : Created f.m (f.adjusted b).allocated.enter f.q := by
    refine ⟨?_,extent',fun j lo => (f.adjusted b).new_slots (by rwa [ch]),fun j lt ne => keep j ne lt⟩
    exact congrArg (fun sc => ({} : Scope) :: sc) changes.scopes
  have issue' := issue (γ := γ) (f := f.adjusted b) charged
  rw [adjusted_x,show (f.adjusted b).q = f.q from rfl] at issue'
  dsimp only [created]
  rw [show concrete.own = item from rfl,show concretePlan.own = budget from rfl,
    show fresh f.m f.value = f.x from rfl]
  iintro ⟨W,B⟩
  imod budget.exchange before atPlan (fun j ne lt => changes.same j lt ne) $$ [$W $B] with ⟨W,B⟩
  imod issue' $$ W with ⟨W,T⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,elem.layout,after.layout,facts⟩

theorem publish_failure (plan : PlanAt f.m f.q b) :
    heap γ f.m.enter ∗ budget γ f.q b ⊢ |==> (heap γ f.failed ∗
      failure γ concretePlan f.m f.q b (.raised f.ex) f.failed []) := by
  let mid := Method.padded f.m 5
  have padded : PlanAt mid f.q b := plan.padded
  have after : PlanAt f.failed f.q b := by
    refine padded.transport ?_ plan.destroyed.runtime
    intro j _ lt
    change (Dynamic.install mid _).blocks[j]? = mid.blocks[j]?
    simp [Dynamic.install,Array.getElem?_push,Nat.ne_of_lt lt]
  have preserve : heap γ f.m.enter ⊢ heap γ mid :=
    heap.transport (fun _ _ h => (Object.holes_at (Array.getElem?_eq_some_iff.mp h).choose 5).trans h)
      plan.destroyed.runtime
  have sz : mid.blocks.size = f.m.blocks.size+5 := Method.padded_size
  have get := Catch.issue (γ := γ) (x := 72) (m := mid) (by omega) plan.destroyed.runtime
  rw [sz] at get
  unfold failure
  change heap γ mid ⊢ |==> (heap γ f.failed ∗ Catch.rights γ (f.m.blocks.size+5) 72) at get
  rw [show concretePlan.own = budget from rfl]
  iintro ⟨W,B⟩
  ihave W := preserve $$ W
  imod get $$ W with ⟨W,E⟩
  imodintro
  iframe
  ipureintro
  exact ⟨rfl,rfl,rfl,after.layout⟩

end Theseus.Library.Mini.Tracked.Build
