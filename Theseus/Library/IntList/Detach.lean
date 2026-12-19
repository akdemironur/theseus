import Theseus.Library.IntList.Extension

/-! Separate the first node from its tail. Advancing the head changes
one scalar field. The former head stays live until scalar delete. -/
namespace Theseus.Library.IntList
open Logic Logic.Indexed

def advance (m : Memory) (s : Site) (n : Node) (xs : List Node) :=
  put m s.field (s.member (.ptr n.loc)) (.ptr (top xs))

def detach (m : Memory) (s : Site) (n : Node) (xs : List Node) :=
  erase (advance m s n xs) n

variable {m : Memory} {s : Site} {n : Node} {xs : List Node} {phase : Phase} {j : Nat}

theorem Site.ownsField (s : Site) : s.owns s.field.block := by simp [Site.owns,Site.field]

@[simp] theorem advance.size : (advance m s n xs).blocks.size = m.blocks.size := put_size
@[simp] theorem detach.size : (detach m s n xs).blocks.size = m.blocks.size :=
  erase.size.trans advance.size

theorem advance.same (ne : s.field.block ≠ j) :
    (advance m s n xs).blocks[j]? = m.blocks[j]? := by simp [advance,put,ne]

theorem Ready.first (h : Ready m s (n::xs) phase) : NodeAt m n (top xs) := by
  cases h.chain
  assumption

theorem Ready.disjoint (h : Ready m s (n::xs) phase) (own : n.owns j) : ¬ footprint s xs j := by
  rintro (site|inside)
  · exact h.distinct j site (inside_cons.mpr (.inl own))
  · exact (separated_cons.mp h.sep).1 _ own inside

theorem Ready.fresh (h : Ready m s (n::xs) phase) (own : n.owns j) :
    s.field.block ≠ j := by rintro rfl; exact h.disjoint own (.inl s.ownsField)

theorem Ready.held (h : Ready m s (n::xs) phase) :
    NodeAt (advance m s n xs) n (top xs) :=
  h.first.transport (fun _ own => advance.same (h.fresh own)) h.runtime

theorem Ready.advance (h : Ready m s (n::xs) phase) :
    Ready (IntList.advance m s n xs) s xs phase := by
  have tail : Chain m xs := by cases h.chain; assumption
  refine ⟨h.nz,(IntList.advance.same (by simp [Site.field])).trans h.header,?_,
    tail.transport ?_ h.runtime,(separated_cons.mp h.sep).2,?_⟩
  · exact h.field.after (w := .ptr (top xs)) trivial
  · intro j inside
    apply IntList.advance.same
    rintro rfl
    exact h.distinct _ s.ownsField (inside_cons.mpr (.inr inside))
  · intro j site inside
    exact h.distinct j site (inside_cons.mpr (.inr inside))

theorem Ready.detach (h : Ready m s (n::xs) phase) :
    Ready (IntList.detach m s n xs) s xs phase :=
  h.advance.transport (fun _ inside => erase.other (fun own => h.disjoint own inside)) h.runtime

theorem Ready.released (h : Ready m s (n::xs) phase) (own : n.owns j) :
    (IntList.detach m s n xs).blocks[j]? = some none :=
  erase.dead h.held.layout.bound own

theorem detach.same (ne : s.field.block ≠ j) (outside : ¬ n.owns j) :
    (detach m s n xs).blocks[j]? = m.blocks[j]? :=
  (erase.other outside).trans (advance.same ne)

theorem Ready.detach_guard (h : Ready m s (n::xs) phase) (g : Guarded m) :
    Guarded (IntList.detach m s n xs) := by
  have nz := h.first.nz
  exact (IntList.detach.same (by simp [Site.field]) (by unfold Node.owns; omega)).trans g

theorem Ready.headSlot (h : Ready m s (n::xs) phase) :
    Slot m s.field (s.member (.ptr n.loc)) 0 ptrTy .live (.ptr n.loc) := h.field

end Theseus.Library.IntList
