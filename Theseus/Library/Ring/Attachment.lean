import Theseus.Library.Ring.Lifetime
import Theseus.Library.Ring.CtorLayout
import Theseus.Library.Ring.Representation

/-! The internal attachment retains each object's cleanup shape. Scalar
contents remain abstract even as the ring wraps and is reused. -/
namespace Theseus.Library.Ring
open Logic Logic.Indexed

abbrev CellMap := Std.TreeMap Nat Value

def Field.image (u : Field) (f : Fresh) (cells : CellMap) : Block :=
  {u.pending f with phase := .live,cells}

theorem Field.address (u : Field) (f : Fresh) :
    f.bs.size+2 ≤ (u.addr f).block ∧ (u.addr f).block ≤ f.bs.size+5 := by
  obtain ⟨low,high⟩ := u.bounded
  simp only [addr,Fresh.atSlot]
  omega

theorem Field.apart (f : Fresh) {u v : Field} (ne : u ≠ v) :
    (u.addr f).block ≠ (v.addr f).block := by
  cases u <;> cases v <;> simp_all [addr,Fresh.atSlot,number]

structure Held (f : Fresh) (m : Memory) : Prop where
  borrowed : f.base.block < f.bs.size
  header : ∃ cells, m.blocks[f.bs.size]? = some (some {f.header .live with cells})
  popper : ∃ cells, m.blocks[f.bs.size+6]? = some (some {f.popper .live true with cells})
  member : ∀ u : Field, ∃ cells, m.blocks[(u.addr f).block]? = some (some (u.image f cells))

variable {f : Fresh} {m out : Memory} {n : Nat}

theorem Held.preserve (h : Held f m)
    (keep : ∀ j b, f.owns j → m.blocks[j]? = some (some b) →
      ∃ cells, out.blocks[j]? = some (some {b with cells})) : Held f out := by
  obtain ⟨_,root⟩ := h.header
  obtain ⟨_,pop⟩ := h.popper
  have a := keep _ _ (.inl rfl) root
  have b := keep _ _ (.inr ⟨by omega,Nat.le_refl _⟩) pop
  refine ⟨h.borrowed,a,b,?_⟩
  intro u
  obtain ⟨_,mem⟩ := h.member u
  have addr := u.address f
  have c := keep _ _ (.inr ⟨addr.1,by omega⟩) mem
  exact c

theorem Held.bound (h : Held f m) : f.bs.size + 6 < m.blocks.size := by
  obtain ⟨_,pres⟩ := h.popper
  exact (Array.getElem?_eq_some_iff.mp pres).choose

def attached : Attachment where
  held := Held
  preserve := Held.preserve
  active h := by
    obtain ⟨_,pres⟩ := h.header
    exact ⟨_,pres,rfl⟩
  bound := Held.bound

theorem Fresh.held (r : Range f.before f.base n) : Held f (f.after n) :=
  ⟨Fresh.before_bound r,⟨∅,f.after_root n⟩,⟨∅,f.after_popper n⟩,
    fun u => ⟨(u.block f n).cells,f.after_field n u⟩⟩

theorem Fresh.after_range (r : Range f.before f.base n) : Range (f.after n) f.base n := by
  obtain ⟨b,h,rest⟩ := r.allocated
  exact ⟨r.nz,⟨b,((f.constructed n).prior _ (Fresh.before_bound r)).trans h,rest⟩,r.runtime⟩

theorem Fresh.live (r : Range f.before f.base n) (pos : 0 < n) (limit : n ≤ 2^32) :
    Live f.site n (f.after n) := by
  have receiver : Receiver (f.after n) f.site.loc (f.header .live) ringName :=
    ⟨Fresh.nz r,f.after_root n,Nat.zero_lt_one,rfl,rfl,rfl,rfl,r.runtime⟩
  have pop : Receiver (f.after n) f.site.popper (f.popper .live true) popperName :=
    ⟨Nat.succ_ne_zero _,f.after_popper n,Nat.zero_lt_one,rfl,rfl,rfl,rfl,r.runtime⟩
  refine ⟨⟨_,_,⟨⟨receiver,rfl,?_,?_⟩,?_,?_⟩,?_,pop,rfl⟩,Fresh.after_range r,pos,limit⟩
  · exact ⟨Field.used.binding f,rfl,rfl⟩
  · exact ⟨Field.limit.binding f,rfl,rfl⟩
  · exact ⟨Field.front.binding f,rfl,rfl⟩
  · exact ⟨Field.data.binding f,rfl,rfl⟩
  · exact ⟨⟨popperId,false,some f.site.popper,0⟩,rfl,rfl⟩

theorem Fresh.slot (r : Range f.before f.base n) (u : Field) :
    Slot (f.after n) (u.addr f) (u.block f n) 0 u.ty .live (u.value f n) :=
  ⟨Nat.succ_ne_zero _,f.after_field n u,Nat.zero_lt_one,rfl,rfl,rfl,rfl,u.typed _ _,r.runtime⟩

end Theseus.Library.Ring
