import Theseus.Library.Mini.View
import Theseus.Library.Mini.PlanView
import Theseus.Library.Mini.RemoveAPI

/-! The plan and vector occupy disjoint blocks. Updating the two
permissions jointly covers the destructor's counter write without
borrowing any unrelated resources. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {m out : Memory} {s : Site} {q next : State} {b c : Budget} {γ : GName}

theorem usingPlan.read (v : Layout m s q) (p : PlanLayout m q.plan) :
    heap γ m ∗ usingPlan concrete concretePlan γ s q b ⊢ ⌜Ready m s q ∧ PlanAt m q.plan b⌝ := by
  change heap γ m ∗ representation γ s q ∗ budget γ q.plan b ⊢ _
  iintro ⟨W,V,B⟩
  ihave %elem := representation.read v $$ [$W $V]
  ihave %plan := budget.read p $$ [$W $B]
  ipureintro
  exact ⟨elem,plan⟩

theorem usingPlan.exchange (h : Ready m s q) (plan : PlanAt m q.plan b)
    (after : Ready out s next) (charged : PlanAt out next.plan c)
    (source : ∀ j, next.touches s j → q.touches s j ∨ m.blocks.size ≤ j)
    (keep : ∀ j, j < m.blocks.size → ¬q.touches s j → out.blocks[j]? = m.blocks[j]?) :
    heap γ m ∗ usingPlan concrete concretePlan γ s q b ⊢ |==>
      (heap γ out ∗ usingPlan concrete concretePlan γ s next c) := by
  have cover := (resources.covers h).append (planBatch.covers plan)
  have unique : ((resources s next ++ planBatch next.plan c).map Prod.fst).Nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨resources.unique after.layout,planBatch.unique _ _,?_⟩
    rintro a ha b hb rfl
    exact after.layout.external _ (resources.member ha) (planBatch.member hb)
  have step := heap.exchange (γ := γ) cover unique
    (fun _ _ mem => (List.mem_append.mp mem).elim (resources.valid after) (planBatch.valid charged))
    (by
      intro k mem
      rw [List.map_append,List.mem_append] at mem
      exact source _ (mem.imp resources.member planBatch.member)) keep after.runtime
  unfold usingPlan
  rw [show concrete.own = representation from rfl,show concretePlan.own = budget from rfl]
  unfold representation budget
  iintro ⟨W,V,B⟩
  ihave H := (tickets.append _ _).2 $$ [$V $B]
  imod step $$ [$W $H] with ⟨W,H⟩
  imodintro
  ihave ⟨V,B⟩ := (tickets.append _ _).1 $$ H
  iframe

theorem usingPlan.retire (h : Ready m s q) (plan : PlanAt m q.plan b)
    (charged : PlanAt out q.plan c)
    (keep : ∀ j, j < m.blocks.size → ¬q.touches s j → out.blocks[j]? = m.blocks[j]?) :
    heap γ m ∗ usingPlan concrete concretePlan γ s q b ⊢ |==> (heap γ out ∗ budget γ q.plan c) := by
  have cover := (resources.covers h).append (planBatch.covers plan)
  have step := heap.exchange (γ := γ) cover (planBatch.unique q.plan c)
    (fun _ _ => planBatch.valid charged) (fun _ mem => .inl (.inr (planBatch.member mem)))
    keep charged.layout.direct.runtime
  change heap γ m ∗ tickets γ (resources s q) ∗ tickets γ (planBatch q.plan b) ⊢ _
  iintro ⟨W,V,B⟩
  ihave H := (tickets.append _ _).2 $$ [$V $B]
  unfold budget
  iapply step $$ [$W $H]

end Theseus.Library.Mini
