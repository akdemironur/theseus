import Theseus.Library.Mini.Construction

/-! Publication marks a fully initialized automatic vector live and
adds its destructor to the enclosing scope. A zero-capacity object
contains no dynamic allocation and preserves the entire old heap. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {m : Memory} {r : Plan} {f : Fresh} {j : Nat}

theorem PlanLayout.bound (h : PlanLayout m r) (mem : r.owns j) : j < m.blocks.size := by
  obtain ⟨_,hb⟩ := h.destroyed
  have hi : r.root + 3 < m.blocks.size := (Array.getElem?_eq_some_iff.mp hb).choose
  exact Nat.lt_of_le_of_lt mem.2 hi

namespace Fresh
variable (f : Fresh) (q : State)

theorem publish :
    (Method.padded (f.stage q 4) 1).onExit dtorName (.loc f.site.loc) = f.after q := by
  have present : (Method.padded (f.stage q 4) 1).blocks[f.site.loc.block]? =
      some (some (f.site.header .constructing)) := by
    simp only [Method.padded,Object.holes,stage,objects,site,Site.loc,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,present,
    show (Method.padded (f.stage q 4) 1).scopes = f.named :: f.rest from rfl]
  change Memory.mk ((Method.padded (f.stage q 4) 1).blocks.setIfInBounds f.bs.size
    (some (f.site.header .live))) (f.scheduled :: f.rest) = _
  simp [Method.padded,Object.holes,stage,objects,after,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem after_root :
    (f.after q).blocks[f.site.root]? = some (some (f.site.header .live)) := by
  simp only [after,objects,site,Array.getElem?_push,Array.size_push]
  repeat' first | rfl | omega | split

theorem after_field (u : Column) :
    (f.after q).blocks[(u.addr f.site).block]? = some (some (u.image f.site q)) := by
  cases u <;> simp only [after,objects,site,Column.addr,Column.number,Array.getElem?_push,Array.size_push]
  all_goals repeat' first | rfl | omega | split

theorem after_vector (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    VectorAt (f.after q) f.site q := by
  have field (u : Column) :
      Slot (f.after q) (u.addr f.site) (u.image f.site q) 0 u.field.ty .live (u.value q) :=
    ⟨u.nz _,f.after_field q u,Nat.zero_lt_one,rfl,rfl,rfl,rfl,u.typed _,rt⟩
  exact ⟨⟨⟨nz,f.after_root q,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,
    ⟨_,(field .plan).present⟩,⟨_,(field .data).present⟩,⟨_,(field .count).present⟩,
    ⟨_,(field .capacity).present⟩⟩,field .plan,field .data,field .count,field .capacity⟩

variable {f}

theorem ready (h : PlanLayout f.before r) :
    Ready (f.after (State.empty r)) f.site (State.empty r) := by
  let q := State.empty r
  have hi : r.loc.block < f.bs.size := (Array.getElem?_eq_some_iff.mp h.direct.present).choose
  have v := f.after_vector q (by omega) h.direct.runtime
  have created := f.created q h.direct.runtime
  have plan := h.transport (fun j _ => created.other j) created.runtime
  refine ⟨⟨v.layout,plan,by simp [State.empty],fun _ => rfl,
    fun ne => False.elim (ne rfl),State.empty_legal _,?_,?_⟩,v,.zero,by simp [State.empty]⟩
  · intro j owned shared
    have lo : f.bs.size ≤ j := by
      simp only [State.owns,State.dynamic,State.empty,ne_eq,not_true_eq_false,false_and,
        inside,List.not_mem_nil,exists_false,or_self,or_false] at owned
      exact owned.1
    exact (Nat.not_lt_of_ge lo) (h.bound shared)
  · simp [State.empty,State.dynamic,inside]

end Fresh
end Theseus.Library.Mini
