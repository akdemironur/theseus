import Theseus.Library.Ring.IteratorLifetime
import Theseus.Library.Ring.IteratorEndpoint

/-! Iterator member identities and cleanup shape survive writes to
the scalar contents. -/
namespace Theseus.Library.Ring.IteratorResult
open Logic Logic.Indexed

abbrev Cells := Std.TreeMap Nat Value

def image (f : IteratorResult) (ty : Ty) (offset : Nat) (cells : Cells) : Block :=
  {f.pending ty offset with phase := .live,cells}

structure Held (f : IteratorResult) (m : Memory) : Prop where
  nz : f.bs.size ≠ 0
  root : ∃ cells, m.blocks[f.root]? = some (some {f.rootBlock .live with cells})
  index : ∃ cells, m.blocks[f.start]? = some (some (f.image .ulong 0 cells))
  parent : ∃ cells, m.blocks[f.start+1]? = some (some (f.image (.ptr (.record ringName)) 8 cells))

variable {f : IteratorResult} {m out : Memory} {a : Addr} {j : Nat}

theorem Held.preserve (h : Held f m)
    (keep : ∀ j b, f.owns j → m.blocks[j]? = some (some b) →
      ∃ cells, out.blocks[j]? = some (some {b with cells})) : Held f out := by
  obtain ⟨_,root⟩ := h.root
  obtain ⟨_,index⟩ := h.index
  obtain ⟨_,parent⟩ := h.parent
  have first := keep _ _ (.inl rfl) root
  have second := keep _ _ (.inr (.inl rfl)) index
  have third := keep _ _ (.inr (.inr rfl)) parent
  exact ⟨h.nz,first,second,third⟩

theorem Held.bound (h : Held f m) : f.start + 1 < m.blocks.size := by
  obtain ⟨_,pres⟩ := h.parent
  exact (Array.getElem?_eq_some_iff.mp pres).choose

theorem Held.live (h : Held f m) (rt : m.constantFloor = none) : Positioned f.site m := by
  obtain ⟨cells,root⟩ := h.root
  exact ⟨{f.rootBlock .live with cells},
    ⟨f.root_nz h.nz,root,Nat.zero_lt_one,rfl,rfl,rfl,rfl,rt⟩,rfl,⟨_,rfl,rfl⟩,⟨_,rfl,rfl⟩⟩

def lifetime : IteratorLifetime iterator where
  held := Held
  preserve := Held.preserve
  active h := by
    obtain ⟨_,pres⟩ := h.root
    exact ⟨_,pres,rfl⟩
  bound := Held.bound
  live := Held.live

theorem after_held (nz : f.bs.size ≠ 0) : Held f (f.after a j) :=
  ⟨nz,⟨∅,allocated_root f a j .live none⟩,
    ⟨(f.indexAt j true).cells,after_index⟩,⟨(f.parentAt a true).cells,after_parent⟩⟩

theorem Held.changed {d : Nat} {W : Nat → Prop} (h : Held f m) (step : Changes m out d W) :
    Held f out :=
  h.preserve (fun j b _ => step.shape j b)

end Theseus.Library.Ring.IteratorResult
