import Theseus.Library.Search.RangeExit
import Theseus.Logic.Transfer
import Theseus.Logic.Changes

/-! Keep the allocation token of the Range<T> and both permissions
for each of its three scalar subobjects. The batch is returned exactly
once on physical retirement. -/
noncomputable section
namespace Theseus.Library.Search.RangeSite
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable (f : RangeSite) (d : Template) (r : Request)

def entries (u : Field) : Batch :=
  [(ownerKey (f.addr u).block,.owner .member (u.ty d) 1),
   (cellKey (f.addr u),.cell 0 (u.ty d) .live (.num (u.value r)))]

def owned : Batch :=
  (ownerKey f.bs.size,.owner .auto d.rangeTy 1) ::
    (f.entries d r .first ++ f.entries d r .last ++ f.entries d r .key)

theorem unique : ((f.owned d r).map Prod.fst).Nodup := by
  simp [owned,entries,cellKey,ownerKey,addr,Field.number]

theorem fresh (k : Logic.Key) (mem : k ∈ (f.owned d r).map Prod.fst) : f.bs.size ≤ k.1 := by
  simp [owned,entries,addr,Field.number,cellKey,ownerKey] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp

theorem atField (u : Field) (rt : (f.site d).before.constantFloor = none) :
    Slot (f.after d r) (f.addr u) (f.live d r u) 0 (u.ty d) .live (.num (u.value r)) := by
  refine ⟨?_,f.ready d r u,Nat.zero_lt_one,rfl,rfl,rfl,rfl,?_,rt⟩
  · cases u <;> simp [addr,Field.number]
  · rcases u.numeric d with h|h <;> rw [h] <;> trivial

variable {f d r} {γ : GName} {n : Nat}

theorem valid (nz : f.bs.size ≠ 0) (rt : (f.site d).before.constantFloor = none) :
    ∀ k e, (k,e) ∈ f.owned d r → Valid (f.after d r) k e := by
  have validField : ∀ (u : Field) k e, (k,e) ∈ f.entries d r u → Valid (f.after d r) k e := by
    intro u k e mem
    have slot := f.atField d r u rt
    simp only [entries,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact .allocation ⟨slot.nz,slot.present,rfl,rfl,rfl⟩
    · exact .element slot
  intro k e mem
  simp only [owned,List.mem_cons,List.mem_append,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|((h|h)|h)
  · exact .allocation ⟨nz,f.headerAt _ _ _ _,rfl,rfl,rfl⟩
  all_goals exact validField _ _ _ h

theorem grant (nz : f.bs.size ≠ 0) (rt : (f.site d).before.constantFloor = none) :
    heap γ (f.site d).before ⊢ |==> (heap γ (f.after d r) ∗ tickets γ (f.owned d r)) := by
  refine Batch.issue (f.unique d r) (valid nz rt) ?_ ?_
  · intro k e v mem
    have prior : k.1 < f.bs.size := (Array.getElem?_eq_some_iff.mp v.present.choose_spec).choose
    exact Nat.not_le_of_lt prior (f.fresh d r k mem)
  · intro k e v
    exact v.transport (f.prior d r _ (Array.getElem?_eq_some_iff.mp v.present.choose_spec).choose) rt

theorem covers : Covers (f.after d r) (f.owned d r) (fun j => f.bs.size ≤ j) := by
  intro k e v lo
  have lt := (Array.getElem?_eq_some_iff.mp v.present.choose_spec).choose
  rw [size] at lt
  have ids : k.1 = f.bs.size ∨ k.1 = (f.addr .first).block ∨ k.1 = (f.addr .last).block ∨
      k.1 = (f.addr .key).block := by simp only [addr,Field.number]; omega
  have sub : ∀ u, k.1 = (f.addr u).block → k ∈ (f.entries d r u).map Prod.fst := by
    intro u eq
    have h := v.single eq (f.ready d r u) rfl
    simpa [entries,addr] using h
  simp only [owned,List.map_cons,List.mem_cons,List.map_append,List.mem_append]
  exact ids.imp (fun eq => v.record eq (f.headerAt d r 3 (f.header d .live)) rfl)
    (fun h => h.elim (fun eq => .inl (.inl (sub _ eq))) (fun h => h.imp (fun eq => .inr (sub _ eq)) (sub _)))

theorem collect (rt : (f.site d).before.constantFloor = none) :
    heap γ (f.entry d r n) ∗ tickets γ (f.owned d r) ⊢ |==> heap γ (f.released d n) := by
  refine Batch.retire ?_
  intro k e h ne
  obtain ⟨b,present⟩ := h.present
  have changes := Changes.holes (f.after d r) n (fun _ => False)
  have old : k.1 < (f.after d r).blocks.size := by
    apply Nat.lt_of_not_ge; intro bad
    rw [show (f.entry d r n).blocks[k.1]? = some none from
      changes.retired _ bad (Array.getElem?_eq_some_iff.mp present).choose] at present
    cases present
  have earlier : Valid (f.after d r) k e := h.transport (Object.holes_at old n).symm rt
  have prior : k.1 < f.bs.size :=
    Nat.lt_of_not_ge (fun ge => ne (covers _ _ earlier ge))
  exact earlier.transport ((Object.holes_at prior (4+n)).trans (f.prior d r _ prior).symm) rt

end Theseus.Library.Search.RangeSite
