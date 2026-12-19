import LifetimeReady

noncomputable section
namespace Transfer.Lifetime
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library.OneField Iris Iris.BI
local bi (IProp CppGF)

variable {m out : Memory} {a b : Item} {n j : Nat} {γ : GName}

namespace Ready
theorem unique (h : Ready m a) : ((permissions a).map Prod.fst).Nodup := by
  cases eq : a.model with
  | none => simp [permissions,eq,ownerKey,cellKey,site,Site.field]
  | some value =>
    obtain ⟨k,x⟩ := value
    have same : point a = some k := by simp [point,eq]
    have left : a.root ≠ k :=
      fun e => h.live.excludes h.lease (.inl e.symm) same
    have right : a.root+1 ≠ k :=
      fun e => h.live.excludes h.lease (.inr e.symm) same
    simp [permissions,eq,ownerKey,cellKey,site,Site.field,left,right]

theorem issue (h : Ready m a) :
    ∀ k e, (k,e) ∈ permissions a → Valid m k e := by
  intro k e mem
  simp only [permissions,List.mem_cons,Prod.mk.injEq] at mem
  rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|mem
  · exact .allocation ⟨h.live.root,h.live.header,rfl,rfl,rfl⟩
  · exact .allocation ⟨h.live.cell.nz,h.live.cell.present,rfl,rfl,rfl⟩
  · exact .element h.live.cell
  cases eq : a.model with
  | none => simp [eq] at mem
  | some value =>
    obtain ⟨j,x⟩ := value
    obtain ⟨nz,entry⟩ := h.payload j x eq
    simp only [eq,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at mem
    rcases mem with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .allocation ⟨nz,entry,rfl,rfl,rfl⟩
    · exact .element ⟨nz,entry,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,h.runtime⟩

theorem cover (h : Ready m a) :
    Covers m (permissions a) (fun j => ScalarMember.owns (site a) j ∨ point a = some j) := by
  intro k e valid inside
  simp only [permissions,List.map_cons,List.mem_cons]
  rcases inside with (left|right)|eq
  · exact .inl (valid.record left h.live.header rfl)
  · exact .inr ((valid.single right h.live.cell.present rfl).imp_right .inl)
  obtain ⟨x,hx⟩ := node eq
  have keys := valid.single rfl (h.payload _ _ hx).2 rfl
  exact .inr (.inr (.inr (by simpa [hx] using keys)))

end Ready

theorem issued {k : Key} (mem : k ∈ (permissions a).map Prod.fst) : k.1 ∈ shape.owned a := by
  simp only [permissions,List.map_cons,List.mem_cons] at mem
  rcases mem with rfl|rfl|rfl|mem
  · exact inside.mpr (.inl (.inl rfl))
  · exact inside.mpr (.inl (.inr rfl))
  · exact inside.mpr (.inl (.inr rfl))
  cases eq : a.model with
  | none => simp [eq] at mem
  | some value =>
    obtain ⟨j,_⟩ := value
    simp only [eq,List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl <;> exact inside.mpr (.inr (by simp [point,eq,ownerKey,cellKey]))

theorem owned : ledger.book.owns [a] j ↔ j ∈ shape.owned a := by
  constructor
  · rintro ⟨_,mem,h⟩
    obtain rfl := List.mem_singleton.mp mem
    exact h
  · exact fun h => ⟨a,List.mem_singleton.mpr rfl,h⟩

theorem transfer (h : Ready m a) (patch : Patch ledger.book [a] [b] m out n)
    (source : ∀ j ∈ shape.owned b, j ∈ shape.owned a ∨ m.blocks.size ≤ j) :
    heap γ m ∗ ledger.bundle γ [a] ⊢ |==> (heap γ out ∗ ledger.bundle γ [b]) := by
  have live : Ready out b := patch.live _ (.head _)
  have update := heap.exchange (γ := γ) h.cover live.unique live.issue
    (fun k hk => (source _ (issued hk)).imp_left inside.mp)
    (fun j lt stale => patch.idle j lt (fun old => stale (inside.mp (owned.mp old)))) live.runtime
  change iprop(heap γ m ∗ (tickets γ (permissions a) ∗ emp) ⊢
    |==> (heap γ out ∗ (tickets γ (permissions b) ∗ emp)))
  iintro ⟨W,H,-⟩
  imod update $$ [$W $H] with ⟨W,H⟩
  imodintro
  iframe

end Transfer.Lifetime
