import Theseus.Library.IntList.Contract
import Theseus.Library.IntList.Exchange
import Theseus.Library.IntList.Physical

/-! Realize the public list view. Its pure component describes the
available allocation shapes. Reading a link or payload additionally
requires the corresponding resource in the recursive assertion. -/
noncomputable section
namespace Theseus.Library.IntList
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {xs : List Node} {j : Nat} {arr : Bool}

theorem Layout.classify (h : Layout m s xs) (own : footprint s xs j) :
    ∃ b, m.blocks[j]? = some (some b) ∧
      (b.storage = .dynamic arr → arr = false ∧ ∃ n ∈ xs, n.root = j) := by
  rcases own with site | ⟨n,mem,within⟩
  · have pos : j = s.root ∨ j = s.field.block := by
      simp only [Site.field,Site.owns] at *
      omega
    rcases pos with rfl|rfl
    · exact ⟨_,h.header,fun eq => by cases eq⟩
    · obtain ⟨_,present⟩ := h.field
      exact ⟨_,present,fun eq => by cases eq⟩
  · have pos : j = n.root ∨ j = n.data.block ∨ j = n.next.block := by
      simp only [Node.owns,Node.data,Node.next] at *
      omega
    have node := h.nodes n mem
    rcases pos with rfl|rfl|rfl
    · refine ⟨_,node.header,fun eq => ⟨?_,n,mem,rfl⟩⟩
      exact (Storage.dynamic.inj eq).symm
    · obtain ⟨_,present⟩ := node.data
      exact ⟨_,present,fun eq => by cases eq⟩
    · obtain ⟨_,present⟩ := node.next
      exact ⟨_,present,fun eq => by cases eq⟩

theorem Layout.present (h : Layout m s xs) (own : footprint s xs j) :
    ∃ b, m.blocks[j]? = some (some b) := by
  obtain ⟨b,present,_⟩ := h.classify (arr := false) own
  exact ⟨b,present⟩

theorem Layout.dynamic (h : Layout m s xs) (own : footprint s xs j) :
    DynamicAt m j arr ↔ arr = false ∧ ∃ n ∈ xs, n.root = j := by
  constructor
  · rintro ⟨b,live,kind⟩
    obtain ⟨_,present,check⟩ := h.classify (arr := arr) own
    cases Option.some.inj (Option.some.inj (live.symm.trans present))
    exact check kind
  · rintro ⟨rfl,n,mem,rfl⟩
    exact ⟨_,(h.nodes n mem).header,rfl⟩

def concrete : View where
  live := fun m s xs => Layout m s xs ∧ Guarded m ∧ m.constantFloor = none
  own := representation
  address := fun h => (h.1.active (.inl rfl)).address
  active := fun h => ⟨_,h.1.header,rfl⟩
  present := fun h => h.1.present
  dynamic := fun h => h.1.dynamic
  frame := fun h keep guard rt => ⟨h.1.transport keep,guard,rt⟩
  guard := fun h => h.2.1
  runtime := fun h => h.2.2
  disjoint := representation.disjoint

theorem Ready.live (h : Ready m s xs) (guard : Guarded m) :
    concrete.live m s xs := ⟨h.layout,guard,h.runtime⟩

end Theseus.Library.IntList
