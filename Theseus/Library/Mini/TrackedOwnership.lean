import Theseus.Library.Mini.Layout
import Theseus.Logic.BatchAgreement
import Theseus.Logic.Transfer

/-! Each completed tracked element owns its dynamic root, two members,
and the readable value of each member. The shared plan itself stays
outside the element so it can be charged exactly once at each call. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure ItemAt (m : Memory) (r : Plan) (x : Item) (phase := Phase.live) : Prop where
  layout : ItemLayout m x phase
  payload : Slot m x.payload (OneField.member x.root 0 .int (.num x.value)) 0 .int .live (.num x.value)
  plan : Slot m x.plan (OneField.member x.root 8 (.ptr planTy) (.ptr r.loc))
    0 (.ptr planTy) .live (.ptr r.loc)

def itemBatch (r : Plan) (x : Item) : Batch :=
  [(ownerKey x.root,.owner (.dynamic false) trackedTy 1),
   (ownerKey x.payload.block,.owner .member .int 1),
   (cellKey x.payload,.cell 0 .int .live (.num x.value)),
   (ownerKey x.plan.block,.owner .member (.ptr planTy) 1),
   (cellKey x.plan,.cell 0 (.ptr planTy) .live (.ptr r.loc))]

def item (γ : GName) (r : Plan) (x : Item) := tickets γ (itemBatch r x)

variable {γ : GName} {m out : Memory} {r : Plan} {x : Item} {phase : Phase}
  {k : Key} {e : Entry}

theorem ItemAt.transport (h : ItemAt m r x phase)
    (keep : ∀ j, x.owns j → Kept m out j) (rt : out.constantFloor = none) :
    ItemAt out r x phase :=
  ⟨h.layout.transport keep rt,
    h.payload.transport (keep _ (by simp [Item.payload,Item.owns])
      (Array.getElem?_eq_some_iff.mp h.payload.present).choose) rt,
    h.plan.transport (keep _ (by simp [Item.plan,Item.owns])
      (Array.getElem?_eq_some_iff.mp h.plan.present).choose) rt⟩

theorem item.read (l : ItemLayout m x phase) :
    heap γ m ∗ item γ r x ⊢ ⌜ItemAt m r x phase⌝ := by
  unfold item heap
  refine tickets.valid.trans ?_
  iintro %ok
  ipureintro
  exact ⟨l,l.payload.slot (ok _ _ (by simp [itemBatch,Item.payload])),
    l.plan.slot (ok _ _ (by simp [itemBatch,Item.plan]))⟩

theorem itemBatch.valid (h : ItemAt m r x phase) (mem : (k,e) ∈ itemBatch r x) :
    Valid m k e := by
  simp only [itemBatch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := x.header phase) ⟨h.layout.direct.nz,h.layout.direct.present,rfl,rfl,rfl⟩
  · exact .allocation (b := OneField.member x.root 0 .int (.num x.value))
      ⟨h.payload.nz,h.payload.present,rfl,rfl,rfl⟩
  · exact .element h.payload
  · exact .allocation (b := OneField.member x.root 8 (.ptr planTy) (.ptr r.loc))
      ⟨h.plan.nz,h.plan.present,rfl,rfl,rfl⟩
  · exact .element h.plan

theorem itemBatch.unique (r : Plan) (x : Item) : ((itemBatch r x).map Prod.fst).Nodup := by
  simp [itemBatch,Item.payload,Item.plan,ownerKey,cellKey]

theorem itemBatch.member (mem : k ∈ (itemBatch r x).map Prod.fst) : x.owns k.1 := by
  simp only [itemBatch,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp [Item.owns,ownerKey,cellKey,Item.payload,Item.plan]

theorem itemBatch.covers (h : ItemAt m r x phase) : Covers m (itemBatch r x) x.owns := by
  intro k e ok inside
  have cases' : k.1 = x.root ∨ k.1 = x.payload.block ∨ k.1 = x.plan.block := by
    simp only [Item.payload,Item.plan]
    unfold Item.owns at inside
    omega
  rcases cases' with a|a|a
  · rw [ok.record a h.layout.direct.present rfl]
    simp [itemBatch]
  · rcases ok.single a h.payload.present rfl with rfl|rfl <;> simp [itemBatch,Item.payload]
  · rcases ok.single a h.plan.present rfl with rfl|rfl <;> simp [itemBatch,Item.plan]

end Theseus.Library.Mini
