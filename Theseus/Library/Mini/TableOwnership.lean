import Theseus.Library.Dynamic.PointerBatch
import Theseus.Library.Mini.Storage
import Theseus.Library.Mini.Table
import Theseus.Library.Mini.Layout

/-! The owner plus every pointer cell, including every spare slot.
The zero-capacity state owns no table and uses a null pointer. -/
noncomputable section
namespace Theseus.Library.Mini
open Logic Logic.Indexed Theseus.Library.Dynamic Dynamic.PointerArray Iris Iris.BI
local bi (IProp CppGF)

def tableBatch (q : State) : Batch :=
  if q.cap = 0 then [] else batch q.table trackedTy (slots q.items q.cap)

def State.hasTable (q : State) (j : Nat) := q.cap ≠ 0 ∧ q.table = j

variable {m : Memory} {s : Site} {q : State} {phase : Phase} {k : Key} {e : Entry} {γ : GName}

theorem tableBatch.iff (h : q.Legal) :
    tickets γ (tableBatch q) ⊣⊢ storage γ q.table q.items q.cap := by
  by_cases zero : q.cap = 0
  · simp only [tableBatch,storage,zero,↓reduceIte,tickets]
    constructor <;> iintro H <;> iexact H
  · simp only [tableBatch,storage,ite_eq_right zero,batch,tickets,
      slots_length (show q.items.length ≤ q.cap from h.space),owner,ptrTy]
    constructor
    · iintro ⟨O,T⟩
      iframe O
      iapply entries.iff.1 $$ T
    · iintro ⟨O,T⟩
      iframe O
      iapply entries.iff.2 $$ T

theorem tableBatch.member (h : k ∈ (tableBatch q).map Prod.fst) : q.hasTable k.1 := by
  unfold tableBatch at h
  split at h
  · contradiction
  · exact ⟨by assumption,(batch.member h).symm⟩

theorem tableBatch.unique (q : State) : ((tableBatch q).map Prod.fst).Nodup := by
  unfold tableBatch
  split
  · exact .nil
  · exact batch.unique ..

theorem tableBatch.read (l : Layout m s q phase)
    (ok : ∀ k e, (k,e) ∈ tableBatch q → Valid m k e) :
    Backing m q.table q.items q.cap := by
  by_cases zero : q.cap = 0
  · have le := l.legal.space
    unfold State.size at le
    rw [zero] at le
    rw [l.zero zero,zero,List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero le)]
    exact .zero
  · rw [tableBatch,ite_eq_right zero] at ok
    obtain ⟨b,h⟩ := batch.read (l.table zero) ok
    exact .live ⟨Nat.pos_of_ne_zero zero,l.legal.limit,l.legal.space,h⟩

theorem tableBatch.valid (h : Backing m q.table q.items q.cap) (mem : (k,e) ∈ tableBatch q) :
    Valid m k e := by
  rcases q with ⟨r,j,xs,cap⟩
  cases h with
  | zero => contradiction
  | live t =>
    simp only [tableBatch,ite_eq_right (Nat.ne_of_gt t.positive)] at mem
    exact batch.valid t.table mem

theorem tableBatch.covers (h : Backing m q.table q.items q.cap) :
    Covers m (tableBatch q) q.hasTable := by
  rcases q with ⟨r,j,xs,cap⟩
  cases h with
  | zero => exact fun _ _ _ mem => (mem.1 rfl).elim
  | live t =>
    simp only [tableBatch,ite_eq_right (Nat.ne_of_gt t.positive)]
    exact fun _ _ ok mem => batch.covers t.table _ _ ok mem.2

end Theseus.Library.Mini
