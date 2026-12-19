import Theseus.Library.Mini.Layout
import Theseus.Logic.BatchAgreement
import Theseus.Logic.Transfer

/-! The vector object owns a record and four scalar subobjects. The
structural layout suffices to recover each field value from its ticket. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

structure VectorAt (m : Memory) (s : Site) (q : State) (phase := Phase.live) : Prop where
  layout : VectorLayout m s phase
  plan : Slot m s.plan (OneField.member s.root 0 (.ptr planTy) (.ptr q.plan.loc))
    0 (.ptr planTy) .live (.ptr q.plan.loc)
  data : Slot m s.data (OneField.member s.root 8 tableTy (.ptr q.ptr))
    0 tableTy .live (.ptr q.ptr)
  count : Slot m s.count (OneField.member s.root 16 .int (.num q.size))
    0 .int .live (.num q.size)
  capacity : Slot m s.capacity (OneField.member s.root 20 .int (.num q.cap))
    0 .int .live (.num q.cap)

def vectorBatch (s : Site) (q : State) : Batch :=
  [(ownerKey s.root,.owner .auto ty 1),
   (ownerKey s.plan.block,.owner .member (.ptr planTy) 1),
   (cellKey s.plan,.cell 0 (.ptr planTy) .live (.ptr q.plan.loc)),
   (ownerKey s.data.block,.owner .member tableTy 1),
   (cellKey s.data,.cell 0 tableTy .live (.ptr q.ptr)),
   (ownerKey s.count.block,.owner .member .int 1),
   (cellKey s.count,.cell 0 .int .live (.num q.size)),
   (ownerKey s.capacity.block,.owner .member .int 1),
   (cellKey s.capacity,.cell 0 .int .live (.num q.cap))]

variable {m out : Memory} {s : Site} {q : State} {phase : Phase} {k : Key} {e : Entry}

theorem VectorAt.transport (h : VectorAt m s q phase) (keep : ∀ j, s.owns j → Kept m out j)
    (rt : out.constantFloor = none) : VectorAt out s q phase :=
  ⟨h.layout.transport keep rt,
    h.plan.transport (keep _ (by simp [Site.owns,Site.plan])
      (Array.getElem?_eq_some_iff.mp h.plan.present).choose) rt,
    h.data.transport (keep _ (by simp [Site.owns,Site.data])
      (Array.getElem?_eq_some_iff.mp h.data.present).choose) rt,
    h.count.transport (keep _ (by simp [Site.owns,Site.count])
      (Array.getElem?_eq_some_iff.mp h.count.present).choose) rt,
    h.capacity.transport (keep _ (by simp [Site.owns,Site.capacity])
      (Array.getElem?_eq_some_iff.mp h.capacity.present).choose) rt⟩

theorem vectorBatch.read (l : VectorLayout m s phase)
    (ok : ∀ k e, (k,e) ∈ vectorBatch s q → Valid m k e) : VectorAt m s q phase :=
  ⟨l,l.plan.slot (ok _ _ (by simp [vectorBatch,Site.plan])),
    l.data.slot (ok _ _ (by simp [vectorBatch,Site.data])),
    l.count.slot (ok _ _ (by simp [vectorBatch,Site.count])),
    l.capacity.slot (ok _ _ (by simp [vectorBatch,Site.capacity]))⟩

theorem vectorBatch.valid (h : VectorAt m s q phase) (mem : (k,e) ∈ vectorBatch s q) :
    Valid m k e := by
  simp only [vectorBatch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
    ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .allocation (b := s.header phase) ⟨h.layout.direct.nz,h.layout.direct.present,rfl,rfl,rfl⟩
  · exact .allocation (b := OneField.member s.root 0 (.ptr planTy) (.ptr q.plan.loc))
      ⟨h.plan.nz,h.plan.present,rfl,rfl,rfl⟩
  · exact .element h.plan
  · exact .allocation (b := OneField.member s.root 8 tableTy (.ptr q.ptr))
      ⟨h.data.nz,h.data.present,rfl,rfl,rfl⟩
  · exact .element h.data
  · exact .allocation (b := OneField.member s.root 16 .int (.num q.size))
      ⟨h.count.nz,h.count.present,rfl,rfl,rfl⟩
  · exact .element h.count
  · exact .allocation (b := OneField.member s.root 20 .int (.num q.cap))
      ⟨h.capacity.nz,h.capacity.present,rfl,rfl,rfl⟩
  · exact .element h.capacity

theorem vectorBatch.unique (s : Site) (q : State) : ((vectorBatch s q).map Prod.fst).Nodup := by
  simp [vectorBatch,Site.plan,Site.data,Site.count,Site.capacity,ownerKey,cellKey]

theorem vectorBatch.member (mem : k ∈ (vectorBatch s q).map Prod.fst) : s.owns k.1 := by
  simp only [vectorBatch,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [Site.owns,Site.plan,Site.data,Site.count,Site.capacity,ownerKey,cellKey]

theorem vectorBatch.covers (h : VectorLayout m s phase) : Covers m (vectorBatch s q) s.owns := by
  intro k e ok within
  have pos : k.1 = s.root ∨ k.1 = s.plan.block ∨ k.1 = s.data.block ∨ k.1 = s.count.block ∨
      k.1 = s.capacity.block := by
    simp only [Site.plan,Site.data,Site.count,Site.capacity]
    unfold Site.owns at within
    omega
  rcases pos with a|a|a|a|a
  · rw [ok.record a h.direct.present rfl]
    simp [vectorBatch]
  · obtain ⟨_,hb⟩ := h.plan
    rcases ok.single a hb rfl with rfl|rfl <;> simp [vectorBatch,Site.plan]
  · obtain ⟨_,hb⟩ := h.data
    rcases ok.single a hb rfl with rfl|rfl <;> simp [vectorBatch,Site.data]
  · obtain ⟨_,hb⟩ := h.count
    rcases ok.single a hb rfl with rfl|rfl <;> simp [vectorBatch,Site.count]
  · obtain ⟨_,hb⟩ := h.capacity
    rcases ok.single a hb rfl with rfl|rfl <;> simp [vectorBatch,Site.capacity]

end Theseus.Library.Mini
