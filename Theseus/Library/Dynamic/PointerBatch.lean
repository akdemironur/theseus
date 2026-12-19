import Theseus.Library.Dynamic.PointerTable
import Theseus.Logic.Transfer
import Theseus.Logic.BatchAgreement

/-! A complete list of permissions for pointer arrays, for exchanging
multiple objects with the heap in a single update. Entries can be
projected back into ordinary region and ownership assertions. -/
noncomputable section
namespace Theseus.Library.Dynamic.PointerArray
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

def entries (j first : Nat) (t : Ty) : List Addr → Batch
  | [] => []
  | a::xs => (cellKey ⟨j,first⟩,.cell 0 (.ptr t) .live (.ptr a)) :: entries j (first+1) t xs

def batch (j : Nat) (t : Ty) (xs : List Addr) : Batch :=
  (ownerKey j,.owner (.dynamic true) (.ptr t) xs.length) :: entries j 0 t xs

variable {γ : GName} {m : Memory} {j first : Nat} {t : Ty} {xs : List Addr} {k : Key}
  {e : Entry} {b : Block}

theorem entries.iff :
    tickets γ (entries j first t xs) ⊣⊢ cells γ ⟨j,first⟩ t xs := by
  induction xs generalizing first with
  | nil => simp only [tickets,entries,cells,List.map_nil,region]; constructor <;> iintro H <;> iexact H
  | cons a xs ih =>
    have recStep := ih (first := first+1)
    simp only [entries,tickets,cells,List.map_cons,region,advance,cell] at recStep ⊢
    constructor
    · iintro ⟨H,T⟩
      iframe H
      iapply recStep.1 $$ T
    · iintro ⟨H,T⟩
      iframe H
      iapply recStep.2 $$ T

theorem entries.mem : (k,e) ∈ entries j first t xs ↔
    ∃ i a, xs[i]? = some a ∧ k = cellKey ⟨j,first+i⟩ ∧ e = .cell 0 (.ptr t) .live (.ptr a) := by
  induction xs generalizing first with
  | nil => simp [entries]
  | cons x xs ih =>
    rw [entries,List.mem_cons,Prod.mk.injEq,ih]
    constructor
    · rintro (⟨rfl,rfl⟩ | ⟨i,a,atIndex,rfl,rfl⟩)
      · exact ⟨0,x,rfl,rfl,rfl⟩
      · refine ⟨i+1,a,atIndex,?_,rfl⟩
        rw [show first+1+i = first+(i+1) by omega]
    · rintro ⟨_|i,a,atIndex,rfl,rfl⟩
      · simp at atIndex
        subst a
        exact .inl ⟨rfl,rfl⟩
      · exact .inr ⟨i,a,atIndex,by rw [show first+1+i = first+(i+1) by omega],rfl⟩

theorem entries.key : k ∈ (entries j first t xs).map Prod.fst ↔
    ∃ i, i < xs.length ∧ k = cellKey ⟨j,first+i⟩ := by
  constructor
  · rintro h
    obtain ⟨⟨k,e⟩,mem,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,a,index,rfl,rfl⟩ := entries.mem.mp mem
    exact ⟨i,(List.getElem?_eq_some_iff.mp index).choose,rfl⟩
  · rintro ⟨i,lt,rfl⟩
    exact List.mem_map.mpr ⟨(_, _),entries.mem.mpr ⟨i,_,List.getElem?_eq_getElem lt,rfl,rfl⟩,rfl⟩

theorem entries.unique (j first : Nat) (t : Ty) (xs : List Addr) :
    ((entries j first t xs).map Prod.fst).Nodup := by
  induction xs generalizing first with
  | nil => exact .nil
  | cons x xs ih =>
    refine List.nodup_cons.mpr ⟨?_,ih _⟩
    intro hit
    obtain ⟨i,_,eq⟩ := entries.key.mp hit
    simp [cellKey] at eq
    omega

theorem batch.key : k ∈ (batch j t xs).map Prod.fst ↔
    k = ownerKey j ∨ ∃ i, i < xs.length ∧ k = cellKey ⟨j,i⟩ := by
  simp only [batch,List.map_cons,List.mem_cons,entries.key,Nat.zero_add]

theorem batch.member (h : k ∈ (batch j t xs).map Prod.fst) : k.1 = j := by
  rcases batch.key.mp h with rfl|⟨i,_,rfl⟩ <;> rfl

theorem batch.unique (j : Nat) (t : Ty) (xs : List Addr) :
    ((batch j t xs).map Prod.fst).Nodup := by
  refine List.nodup_cons.mpr ⟨?_,entries.unique ..⟩
  intro hit
  obtain ⟨i,_,eq⟩ := entries.key.mp hit
  simp [cellKey,ownerKey] at eq

theorem batch.covers (h : Table m j t b xs) : Covers m (batch j t xs) (fun n => j = n) := by
  intro k e ok atBlock
  apply batch.key.mpr
  cases ok with
  | allocation => exact .inl (congrArg ownerKey atBlock.symm)
  | @element a c _ _ _ _ slot =>
    change j = a.block at atBlock
    subst j
    cases Option.some.inj (Option.some.inj (h.allocated.present.symm.trans slot.present))
    exact .inr ⟨a.index,by rw [← h.allocated.extent]; exact slot.bound,rfl⟩

theorem batch.valid (h : Table m j t b xs) (mem : (k,e) ∈ batch j t xs) : Valid m k e := by
  rw [batch,List.mem_cons,Prod.mk.injEq,entries.mem] at mem
  rcases mem with ⟨rfl,rfl⟩ | ⟨i,a,atIndex,rfl,rfl⟩
  · exact .allocation h.allocated
  · rw [Nat.zero_add]
    exact .element (h.slot _ _ atIndex)

theorem batch.read (simple : Simple m j) (ok : ∀ k e, (k,e) ∈ batch j t xs → Valid m k e) :
    ∃ b, Table m j t b xs := by
  obtain ⟨_,b,hb,plain⟩ := simple
  have allocation : Allocation m j b (.dynamic true) (.ptr t) xs.length := by
    have owner := ok _ _ (List.mem_cons_self ..)
    cases owner with
    | allocation a =>
      cases Option.some.inj (Option.some.inj (hb.symm.trans a.present))
      exact a
  refine ⟨b,allocation,plain,?_⟩
  intro i d atIndex
  have present : Valid m (cellKey ⟨j,i⟩) (.cell 0 (.ptr t) .live (.ptr d)) :=
    ok _ _ (.tail _ (entries.mem.mpr ⟨i,d,atIndex,by rw [Nat.zero_add],rfl⟩))
  cases present with
  | @element a c _ _ _ _ slot =>
    cases Option.some.inj (Option.some.inj (hb.symm.trans slot.present))
    exact slot

end Theseus.Library.Dynamic.PointerArray
