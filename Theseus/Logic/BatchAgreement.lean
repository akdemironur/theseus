import Theseus.Logic.Batch

/-! Separate tickets own distinct keys, including when a representation
contains a variable number of entries. -/
noncomputable section
namespace Theseus.Logic.tickets
open Iris Iris.BI
local bi (IProp CppGF)

variable {xs ys : Batch} {γ : GName} {P : Facts} {k : Key} {e : Entry}

theorem extract (mem : (k,e) ∈ xs) : tickets γ xs ⊢ ticket γ k e := by
  induction xs with
  | nil => contradiction
  | cons p xs ih =>
    rcases p with ⟨j,v⟩
    rw [tickets]
    cases mem with
    | head => iintro ⟨X,-⟩; iexact X
    | tail _ mem => iintro ⟨-,H⟩; iapply ih mem $$ H

theorem valid : inventory γ P ∗ tickets γ xs ⊢ ⌜∀ k e, (k,e) ∈ xs → P k e⌝ := by
  iterate 3 (apply BIBase.Entails.trans _ pure_forall.mpr; apply forall_intro; intro)
  iintro ⟨H,L⟩
  rename_i k e mem
  ihave X := extract mem $$ L
  iapply inventory.lookup $$ [$H $X]

theorem excludes : ticket γ k e ∗ tickets γ xs ⊢ ⌜k ∉ xs.map Prod.fst⌝ := by
  by_cases mem : k ∈ xs.map Prod.fst
  · obtain ⟨⟨j,v⟩,occurs,rfl⟩ := List.mem_map.mp mem
    iintro ⟨X,L⟩
    ihave Y := extract occurs $$ L
    ihave %bad := ticket.exclusive $$ [$X $Y]
    contradiction
  · iintro _; ipureintro; exact mem

theorem nodup : tickets γ xs ⊢ ⌜(xs.map Prod.fst).Nodup⌝ := by
  induction xs with
  | nil => iintro _; ipureintro; exact .nil
  | cons p xs ih =>
    rcases p with ⟨j,v⟩
    rw [tickets]
    iintro ⟨X,L⟩
    ihave %fresh := excludes $$ [$X $L]
    ihave %rest := ih $$ L
    ipureintro
    exact List.nodup_cons.mpr ⟨fresh,rest⟩

theorem disjoint : tickets γ xs ∗ tickets γ ys ⊢ ⌜∀ k ∈ xs.map Prod.fst, k ∉ ys.map Prod.fst⌝ := by
  iterate 2 (apply BIBase.Entails.trans _ pure_forall.mpr; apply forall_intro; intro)
  rename_i k mem
  obtain ⟨⟨_,v⟩,occurs,rfl⟩ := List.mem_map.mp mem
  iintro ⟨L,R⟩
  ihave X := extract occurs $$ L
  iapply excludes $$ [$X $R]

end Theseus.Logic.tickets
