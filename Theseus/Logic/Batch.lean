import Theseus.Logic.IndexedLifetime

/-! Allocate or retire a finite family of tickets at once. The temporary
interpretations mask exactly the keys whose fragments are still to be
issued or have already been collected. -/
noncomputable section
namespace Theseus.Logic
open Iris Iris.BI
local bi (IProp CppGF)

abbrev Batch := List (Key × Entry)

def tickets (γ : GName) : Batch → Assertion
  | [] => iprop(emp)
  | (k,e) :: rest => iprop(ticket γ k e ∗ tickets γ rest)

namespace Batch

private def masked (P : Facts) (xs : Batch) : Facts :=
  fun k e => P k e ∧ k ∉ xs.map Prod.fst

variable {xs : Batch} {γ : GName} {P Q : Facts}

private theorem grant (unique : (xs.map Prod.fst).Nodup)
    (valid : ∀ k e, (k,e) ∈ xs → P k e) :
    inventory γ (masked P xs) ⊢ |==> (inventory γ P ∗ tickets γ xs) := by
  induction xs with
  | nil =>
    simp only [tickets]
    iintro H
    imodintro
    ihave H := inventory.map (P := masked P []) (Q := P) (fun _ _ h => h.1) $$ H
    iframe
  | cons p xs ih =>
    obtain ⟨k,e⟩ := p
    simp only [List.map_cons,List.nodup_cons] at unique
    have absent : ∀ v, ¬masked P ((k,e)::xs) k v :=
      fun _ h => h.2 (List.mem_cons_self ..)
    have keep : ExceptKey k (masked P ((k,e)::xs)) (masked P xs) :=
      fun _ _ _ h => ⟨h.1,fun mem => h.2 (.tail _ mem)⟩
    have here : masked P xs k e := ⟨valid _ _ (.head _),unique.1⟩
    simp only [tickets]
    iintro H
    imod inventory.issue absent keep here $$ H with ⟨H,X⟩
    imod ih unique.2 (fun _ _ mem => valid _ _ (.tail _ mem)) $$ H with ⟨H,Xs⟩
    imodintro
    iframe

private theorem collect : inventory γ P ∗ tickets γ xs ⊢ |==> inventory γ (masked P xs) := by
  induction xs with
  | nil =>
    simp only [tickets]
    iintro ⟨H,-⟩
    imodintro
    iapply inventory.map (P := P) (fun _ _ h => ⟨h,by simp⟩) $$ H
  | cons p xs ih =>
    obtain ⟨k,e⟩ := p
    have keep : ExceptKey k (masked P xs) (masked P ((k,e)::xs)) := by
      intro j x ne h
      exact ⟨h.1,by simp [Ne.symm ne,h.2]⟩
    simp only [tickets]
    iintro ⟨H,X,Xs⟩
    imod ih $$ [$H $Xs] with H
    iapply inventory.retire keep $$ [$H $X]

theorem issue (unique : (xs.map Prod.fst).Nodup)
    (valid : ∀ k e, (k,e) ∈ xs → Q k e)
    (fresh : ∀ k e, P k e → k ∉ xs.map Prod.fst) (preserve : ∀ k e, P k e → Q k e) :
    inventory γ P ⊢ |==> (inventory γ Q ∗ tickets γ xs) :=
  (inventory.map (fun k e h => ⟨preserve k e h,fresh k e h⟩)).trans (grant unique valid)

theorem retire (preserve : ∀ k e, P k e → k ∉ xs.map Prod.fst → Q k e) :
    inventory γ P ∗ tickets γ xs ⊢ |==> inventory γ Q := by
  iintro H
  imod collect $$ H with H
  imodintro
  iapply inventory.map (P := masked P xs) (fun k e h => preserve k e h.1 h.2) $$ H

end Batch
end Theseus.Logic
