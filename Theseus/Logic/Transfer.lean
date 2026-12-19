import Theseus.Logic.Batch

/-! Exchange permissions for a finite set of blocks in a single update.
The new set may contain newly allocated storage. Consuming permissions
for all objects in a changed block is sufficient to frame every key in
the rest of the caller's store. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {xs ys : Batch}

theorem tickets.append (xs ys : Batch) :
    tickets γ (xs ++ ys) ⊣⊢ tickets γ xs ∗ tickets γ ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append,tickets]
    constructor
    · iintro X; iframe
    · iintro ⟨-,X⟩; iexact X
  | cons x xs ih =>
    rcases x with ⟨k,e⟩
    simp only [List.cons_append,tickets]
    constructor
    · iintro ⟨X,H⟩
      ihave ⟨L,R⟩ := ih.1 $$ H
      iframe
    · iintro ⟨⟨X,L⟩,R⟩
      iframe X
      iapply ih.2 $$ [$L $R]

/-- Consume the old entries, then issue the replacement set. The
intermediate world excludes *all* keys about to be issued. -/
theorem Batch.exchange {P Q : Facts}
    (unique : (ys.map Prod.fst).Nodup)
    (valid : ∀ k e, (k,e) ∈ ys → Q k e)
    (transfer : ∀ k e, P k e → k ∉ xs.map Prod.fst → Q k e ∧ k ∉ ys.map Prod.fst) :
    inventory γ P ∗ tickets γ xs ⊢ |==> (inventory γ Q ∗ tickets γ ys) := by
  let mid : Facts := fun k e => Q k e ∧ k ∉ ys.map Prod.fst
  iintro H
  imod Batch.retire (Q := mid) transfer $$ H with H
  iapply Batch.issue (P := mid) unique valid (fun _ _ h => h.2) (fun _ _ h => h.1) $$ H

namespace Indexed

def Covers (m : Memory) (xs : Batch) (W : Nat → Prop) : Prop :=
  ∀ k e, Valid m k e → W k.1 → k ∈ xs.map Prod.fst

variable {m out : Memory} {k : Key} {e : Entry} {j : Nat} {b : Block}
  {W V : Nat → Prop}

theorem Covers.append (left : Covers m xs W) (right : Covers m ys V) :
    Covers m (xs ++ ys) (fun j => W j ∨ V j) := by
  intro k e h either
  rw [List.map_append,List.mem_append]
  exact either.imp (left _ _ h) (right _ _ h)

/-- A scalar or pointer block of extent one has just two possible keys. -/
theorem Valid.single (h : Valid m k e) (atBlock : k.1 = j)
    (present : m.blocks[j]? = some (some b)) (one : b.size = 1) :
    k = ownerKey j ∨ k = cellKey ⟨j,0⟩ := by
  cases h with
  | allocation => exact .inl (congrArg ownerKey atBlock)
  | @element a c _ _ _ _ slot =>
    change a.block = j at atBlock
    subst j
    cases Option.some.inj (Option.some.inj (slot.present.symm.trans present))
    have idx := slot.bound
    rw [one] at idx
    exact .inr (congrArg cellKey (by cases a; simp_all))

/-- A record root has a storage permission but no scalar value ticket. -/
theorem Valid.record {name : String} (h : Valid m k e) (atBlock : k.1 = j)
    (present : m.blocks[j]? = some (some b)) (record : b.ty = some (.record name)) :
    k = ownerKey j := by
  cases h with
  | allocation => exact congrArg ownerKey atBlock
  | @element a c _ t _ v slot =>
    change a.block = j at atBlock
    subst j
    cases Option.some.inj (Option.some.inj (slot.present.symm.trans present))
    have eq := Option.some.inj (slot.ty.symm.trans record)
    subst t
    have impossible := slot.shape
    cases v <;> simp [Shape,Memory.scalarElement] at impossible

theorem heap.exchange (consume : Covers m xs W) (unique : (ys.map Prod.fst).Nodup)
    (valid : ∀ k e, (k,e) ∈ ys → Valid out k e)
    (source : ∀ k ∈ ys.map Prod.fst, W k.1 ∨ m.blocks.size ≤ k.1)
    (preserve : ∀ j : Nat, j < m.blocks.size → ¬W j → out.blocks[j]? = m.blocks[j]?)
    (runtime : out.constantFloor = none) :
    heap γ m ∗ tickets γ xs ⊢ |==> (heap γ out ∗ tickets γ ys) := by
  refine Batch.exchange unique valid ?_
  intro k e h keep
  obtain ⟨_,hb⟩ := h.present
  have lt := (Array.getElem?_eq_some_iff.mp hb).choose
  have outside : ¬W k.1 := fun hw => keep (consume k e h hw)
  exact ⟨h.transport (preserve _ lt outside) runtime,
    fun used => (source _ used).elim outside (Nat.not_le_of_lt lt)⟩

end Indexed
end Theseus.Logic
