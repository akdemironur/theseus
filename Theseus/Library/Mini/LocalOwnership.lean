import Theseus.Library.Mini.LocalAPI
import Theseus.Library.Mini.LocalObjects

/-! The automatic and dynamic Tracked batches share all member
permissions. Only the storage kind of the complete object differs. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def localBatch (r : Plan) (x : Item) : Batch :=
  (ownerKey x.root,.owner .auto trackedTy 1) :: (itemBatch r x).tail

def localView : LocalView where
  live := LocalItem
  own := fun γ r x => tickets γ (localBatch r x)
  borrow := Tracked.Members
  source h := h.members
  active h := ⟨_,h.direct.present,rfl⟩
  extend h keep rt := h.transport (fun j own lt => keep j lt own) rt

variable {γ : GName} {m out : Memory} {f : Fresh} {r : Plan} {b : Budget} {x : Item}
  {id : String} {k : Key} {e : Entry} {n : Int}

theorem localBatch.keys : (localBatch r x).map Prod.fst = (itemBatch r x).map Prod.fst := rfl

theorem localBatch.valid (h : LocalItem m r x id) (mem : (k,e) ∈ localBatch r x) :
    Valid m k e := by
  simp only [localBatch,itemBatch,List.tail_cons,List.mem_cons,List.not_mem_nil,or_false,
    Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := x.localHeader id) ⟨h.direct.nz,h.direct.present,rfl,rfl,rfl⟩
  · exact .allocation (b := OneField.member x.root 0 .int (.num x.value))
      ⟨h.members.payload.nz,h.members.payload.present,rfl,rfl,rfl⟩
  · exact .element h.members.payload
  · exact .allocation (b := OneField.member x.root 8 (.ptr planTy) (.ptr r.loc))
      ⟨h.members.plan.nz,h.members.plan.present,rfl,rfl,rfl⟩
  · exact .element h.members.plan

theorem localBatch.covers (h : LocalItem m r x id) : Covers m (localBatch r x) x.owns := by
  intro k e ok inside
  rw [localBatch.keys]
  have cases' : k.1 = x.root ∨ k.1 = x.payload.block ∨ k.1 = x.plan.block := by
    simp only [Item.payload,Item.plan]
    unfold Item.owns at inside
    omega
  rcases cases' with a|a|a
  · rw [ok.record a h.direct.present rfl]
    simp [itemBatch]
  · rcases ok.single a h.members.payload.present rfl with rfl|rfl <;> simp [itemBatch,Item.payload]
  · rcases ok.single a h.members.plan.present rfl with rfl|rfl <;> simp [itemBatch,Item.plan]

theorem LocalEffect.issuePlan (h : LocalEffect f out f.planScope)
    (plan : PlanAt out f.plan Budget.initial) :
    heap γ f.before ⊢ |==> (heap γ out ∗ budget γ f.plan Budget.initial) := by
  refine Batch.issue (planBatch.unique _ _) (fun _ _ mem => planBatch.valid plan mem) ?_ ?_
  · intro k e ok mem
    obtain ⟨_,present⟩ := ok.present
    exact Nat.not_lt_of_ge (planBatch.member mem).1 (Array.getElem?_eq_some_iff.mp present).choose
  · intro k e ok
    obtain ⟨_,present⟩ := ok.present
    exact ok.transport (h.other _ (Array.getElem?_eq_some_iff.mp present).choose) h.runtime

theorem LocalEffect.issueItem (h : LocalEffect f out f.trackedScope)
    (live : LocalItem out r (f.item n) f.id) :
    heap γ f.before ⊢ |==> (heap γ out ∗ localView.own γ r (f.item n)) := by
  refine Batch.issue (xs := localBatch r (f.item n)) (itemBatch.unique _ _)
    (fun _ _ mem => localBatch.valid live mem) ?_ ?_
  · intro k e ok mem
    obtain ⟨_,present⟩ := ok.present
    rw [localBatch.keys] at mem
    exact Nat.not_lt_of_ge (itemBatch.member mem).1 (Array.getElem?_eq_some_iff.mp present).choose
  · intro k e ok
    obtain ⟨_,present⟩ := ok.present
    exact ok.transport (h.other _ (Array.getElem?_eq_some_iff.mp present).choose) h.runtime

theorem LocalItem.retire (h : LocalItem m r x id) (before : PlanAt m r b)
    (after : PlanAt out r b.record)
    (same : ∀ j, j < m.blocks.size → ¬x.owns j → ¬r.owns j → out.blocks[j]? = m.blocks[j]?) :
    heap γ m ∗ budget γ r b ∗ localView.own γ r x ⊢ |==> (heap γ out ∗ budget γ r b.record) := by
  have cover := (planBatch.covers before).append (localBatch.covers h)
  have step := heap.exchange (γ := γ) cover (planBatch.unique r b.record)
    (fun _ _ => planBatch.valid after) (fun _ mem => .inl (.inl (planBatch.member mem)))
    (fun j lt away => same j lt (fun own => away (.inr own)) (fun own => away (.inl own)))
    after.destroyed.runtime
  change heap γ m ∗ tickets γ (planBatch r b) ∗ tickets γ (localBatch r x) ⊢ _
  iintro ⟨W,B,T⟩
  ihave H := (tickets.append _ _).2 $$ [$B $T]
  unfold budget
  iapply step $$ [$W $H]

end Theseus.Library.Mini
