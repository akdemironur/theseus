import Theseus.Library.Mini.PlanModel
import Theseus.Library.Mini.Layout
import Theseus.Logic.BatchAgreement
import Theseus.Logic.Transfer

/-! Ownership of the plan belongs to the caller. Multiple vectors and
elements can point to the same plan without duplicating its tickets. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure PlanAt (m : Memory) (q : Plan) (b : Budget) : Prop where
  layout : PlanLayout m q
  allocations : Slot m q.allocations (OneField.member q.root 0 .int (.num b.allocations))
    0 .int .live (.num b.allocations)
  copies : Slot m q.copies (OneField.member q.root 4 .int (.num b.copies))
    0 .int .live (.num b.copies)
  destroyed : Slot m q.destroyed (OneField.member q.root 8 .int (.num b.destroyed))
    0 .int .live (.num b.destroyed)

def planBatch (q : Plan) (b : Budget) : Batch :=
  [(ownerKey q.root,.owner .auto planTy 1),
   (ownerKey q.allocations.block,.owner .member .int 1),
   (cellKey q.allocations,.cell 0 .int .live (.num b.allocations)),
   (ownerKey q.copies.block,.owner .member .int 1),
   (cellKey q.copies,.cell 0 .int .live (.num b.copies)),
   (ownerKey q.destroyed.block,.owner .member .int 1),
   (cellKey q.destroyed,.cell 0 .int .live (.num b.destroyed))]

def budget (γ : GName) (q : Plan) (b : Budget) := tickets γ (planBatch q b)

variable {γ : GName} {m out : Memory} {q : Plan} {b next : Budget}
  {k : Key} {e : Entry}

theorem PlanAt.transport (h : PlanAt m q b)
    (keep : ∀ j, q.owns j → Kept m out j) (rt : out.constantFloor = none) :
    PlanAt out q b := by
  refine ⟨h.layout.transport keep rt,
    h.allocations.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.allocations.present).choose) rt,
    h.copies.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.copies.present).choose) rt,
    h.destroyed.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.destroyed.present).choose) rt⟩ <;>
    simp [Plan.owns,Plan.allocations,Plan.copies,Plan.destroyed]

theorem budget.read (l : PlanLayout m q) : heap γ m ∗ budget γ q b ⊢ ⌜PlanAt m q b⌝ := by
  unfold budget heap
  refine tickets.valid.trans ?_
  iintro %ok
  ipureintro
  exact ⟨l,l.allocations.slot (ok _ _ (by simp [planBatch,Plan.allocations])),
    l.copies.slot (ok _ _ (by simp [planBatch,Plan.copies])),
    l.destroyed.slot (ok _ _ (by simp [planBatch,Plan.destroyed]))⟩

theorem planBatch.valid (h : PlanAt m q b) (mem : (k,e) ∈ planBatch q b) :
    Valid m k e := by
  simp only [planBatch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := q.header .live) ⟨h.layout.direct.nz,h.layout.direct.present,rfl,rfl,rfl⟩
  · exact .allocation (b := OneField.member q.root 0 .int (.num b.allocations))
      ⟨h.allocations.nz,h.allocations.present,rfl,rfl,rfl⟩
  · exact .element h.allocations
  · exact .allocation (b := OneField.member q.root 4 .int (.num b.copies))
      ⟨h.copies.nz,h.copies.present,rfl,rfl,rfl⟩
  · exact .element h.copies
  · exact .allocation (b := OneField.member q.root 8 .int (.num b.destroyed))
      ⟨h.destroyed.nz,h.destroyed.present,rfl,rfl,rfl⟩
  · exact .element h.destroyed

theorem planBatch.unique (q : Plan) (b : Budget) : ((planBatch q b).map Prod.fst).Nodup := by
  simp [planBatch,Plan.allocations,Plan.copies,Plan.destroyed,ownerKey,cellKey]

theorem planBatch.member (mem : k ∈ (planBatch q b).map Prod.fst) : q.owns k.1 := by
  simp only [planBatch,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Plan.owns,ownerKey,cellKey,Plan.allocations,Plan.copies,Plan.destroyed]

theorem planBatch.covers (h : PlanAt m q b) : Covers m (planBatch q b) q.owns := by
  intro k e ok inside
  have cases' : k.1 = q.root ∨ k.1 = q.allocations.block ∨ k.1 = q.copies.block ∨
      k.1 = q.destroyed.block := by
    simp only [Plan.allocations,Plan.copies,Plan.destroyed]
    unfold Plan.owns at inside
    omega
  rcases cases' with a|a|a|a
  · rw [ok.record a h.layout.direct.present rfl]
    simp [planBatch]
  · rcases ok.single a h.allocations.present rfl with rfl|rfl <;> simp [planBatch,Plan.allocations]
  · rcases ok.single a h.copies.present rfl with rfl|rfl <;> simp [planBatch,Plan.copies]
  · rcases ok.single a h.destroyed.present rfl with rfl|rfl <;> simp [planBatch,Plan.destroyed]

theorem budget.exchange (before : PlanAt m q b) (after : PlanAt out q next)
    (other : ∀ j, ¬q.owns j → Kept m out j) :
    heap γ m ∗ budget γ q b ⊢ |==> (heap γ out ∗ budget γ q next) :=
  heap.exchange (planBatch.covers before) (planBatch.unique q next)
    (fun _ _ => planBatch.valid after) (fun _ mem => .inl (planBatch.member mem))
    (fun j lt ne => other j ne lt) after.layout.direct.runtime

end Theseus.Library.Mini
