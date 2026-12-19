import Theseus.Library.Dynamic.Storage
import Theseus.Logic.ArrayOwnership

/-! The free permission and all access permissions are split on publication.
Release recombines them at the allocation base, including for extent zero. -/
noncomputable section
namespace Theseus.Library.Dynamic
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {γ : GName} {m out : Memory} {arr : Bool} {n j g : Nat} {b : Block}
  {xs : List Int} {vs : List Value}

theorem Allocated.issue (h : Allocated m out arr n (some xs)) :
    heap γ m ⊢ |==> (heap γ out ∗ owner γ m.blocks.size (.dynamic arr) .int n ∗
      slice γ (addr m) 0 xs) := by
  obtain ⟨b,_,a,_,len,slots⟩ := h.storage
  subst n
  exact fresh_array (by simp) a slots h.preserve h.runtime

theorem Allocated.issue_uninit (h : Allocated m out arr n none) :
    heap γ m ⊢ |==> (heap γ out ∗ owner γ m.blocks.size (.dynamic arr) .int n ∗
      region γ (addr m) 0 .int (List.replicate n .uninit)) := by
  obtain ⟨b,_,a,_,slots⟩ := h.storage
  have contents : ∀ i v, (List.replicate n Value.uninit)[i]? = some v →
      Slot out ⟨m.blocks.size,i⟩ b 0 .int .live v := by
    intro i v hv
    have lt := (List.getElem?_eq_some_iff.mp hv).choose
    rw [List.length_replicate] at lt
    rw [List.getElem?_replicate_of_lt lt] at hv
    cases Option.some.inj hv
    exact slots i lt
  simpa only [addr,List.length_replicate] using
    fresh_region (γ := γ) (kind := .dynamic arr) (by simp)
      (by simpa only [List.length_replicate] using a) contents h.preserve h.runtime

/-- Works also for a mixture of written and unwritten slots. -/
theorem reclaim_region (a : Allocation m j b (.dynamic arr) .int vs.length)
    (rt : m.constantFloor = none) :
    heap γ m ∗ owner γ j (.dynamic arr) .int vs.length ∗ region γ ⟨j,0⟩ g .int vs ⊢
      |==> heap γ (released m j) :=
  retire_region a (released_at a.present) (fun _ => released_other m) rt

theorem reclaim (a : Allocation m j b (.dynamic arr) .int xs.length)
    (rt : m.constantFloor = none) :
    heap γ m ∗ owner γ j (.dynamic arr) .int xs.length ∗ slice γ ⟨j,0⟩ g xs ⊢
      |==> heap γ (released m j) :=
  retire_array a (released_at a.present) (fun _ => released_other m) rt

theorem Allocated.borrow_cannot_delete (h : Allocated m out arr n (some xs)) :
    ¬ ∀ γ, iprop(heap γ out ∗ slice γ (addr m) 0 xs ⊢ |==> heap γ (released out m.blocks.size)) := by
  obtain ⟨_,_,a,_⟩ := h.storage
  exact borrow_cannot_free (P := fun γ => slice γ (addr m) 0 xs)
    (m := m) (j := m.blocks.size) (n := n) (kind := .dynamic arr) (t := .int)
    (fun _ => h.issue) (released_at a.present)

end Theseus.Library.Dynamic
