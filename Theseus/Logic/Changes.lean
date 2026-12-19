import Theseus.Logic.CounterAPI
import Theseus.Logic.Slice

/-! Physical effects of method calls that mutate scalar cells and retire
all their own local storage. A client can compose these effects without
naming the contents of any private field. -/
namespace Theseus.Logic.Indexed

structure Changes (m out : Memory) (cost : Nat) (writes : Nat → Prop) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size + cost
  retired : ∀ j, m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none
  dead : ∀ j : Nat, m.blocks[j]? = some none → out.blocks[j]? = some none
  shape : ∀ (j : Nat) (b : Block), m.blocks[j]? = some (some b) →
    ∃ cells, out.blocks[j]? = some (some {b with cells})
  same : ∀ j, j < m.blocks.size → ¬writes j → out.blocks[j]? = m.blocks[j]?

namespace Changes
variable {m mid out : Memory} {a : Addr} {b : Block} {n d e : Nat} {W V : Nat → Prop}

theorem refl (m : Memory) (W : Nat → Prop) : Changes m m 0 W :=
  ⟨rfl,rfl,by omega,fun _ h => h,fun _ b h => ⟨b.cells,h⟩,fun _ _ _ => rfl⟩

theorem widen (h : Changes m out d W) (incl : ∀ j, W j → V j) : Changes m out d V :=
  {h with same := fun j lt nv => h.same j lt (fun w => nv (incl j w))}

theorem trans (h : Changes m mid d W) (next : Changes mid out e W) :
    Changes m out (d+e) W := by
  have size := h.size
  refine ⟨next.scopes.trans h.scopes,by rw [next.size,size,Nat.add_assoc],?_,
    fun j f => next.dead j (h.dead j f),?_,?_⟩
  · intro j lo hi
    rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
    · exact next.dead j (h.retired j lo lt)
    · exact next.retired j ge hi
  · intro j b hb
    obtain ⟨cells,hb'⟩ := h.shape j b hb
    exact next.shape j {b with cells} hb'
  · intro j lt nw
    exact (next.same j (by omega) nw).trans (h.same j lt nw)

theorem runtime (h : Changes m out d W) (rt : m.constantFloor = none) :
    out.constantFloor = none := by simpa [Memory.constantFloor,h.scopes] using rt

theorem range (h : Changes m out d W) (r : Range m a n) : Range out a n := by
  obtain ⟨b,hb,ty,el,le⟩ := r.allocated
  obtain ⟨_,eq⟩ := h.shape _ _ hb
  exact ⟨r.nz,⟨_,eq,ty,el,le⟩,h.runtime r.runtime⟩

theorem write {g : Nat} {ty : Ty} {v : Value} (h : Slot m a b g ty .live v)
    (w : Value) (allow : W a.block) : Changes m (put m a b w) 0 W := by
  have lt := (Array.getElem?_eq_some_iff.mp h.present).choose
  refine ⟨rfl,by simp [put],?_,?_,?_,?_⟩
  · simp only [put,Array.size_setIfInBounds]; omega
  · intro j hj
    have ne : a.block ≠ j := by rintro rfl; rw [h.present] at hj; cases hj
    simp [put,ne,hj]
  · intro j c hj
    by_cases ne : a.block = j
    · subst j
      cases Option.some.inj (Option.some.inj (h.present.symm.trans hj))
      exact ⟨b.cells.insert a.index w,by simp [put,lt]⟩
    · exact ⟨c.cells,by simp [put,ne,hj]⟩
  · intro j _ no
    have ne : a.block ≠ j := by rintro rfl; exact no allow
    simp [put,ne]

theorem holes (m : Memory) (n : Nat) (W : Nat → Prop) :
    Changes m {m with blocks := Object.holes m.blocks n} n W := by
  refine ⟨rfl,Object.holes_size _ _,?_,?_,?_,fun _ lt _ => Object.holes_at lt n⟩
  · intro j lo hi
    change j < (Object.holes m.blocks n).size at hi
    change (Object.holes m.blocks n)[j]? = some none
    induction n with
    | zero => exact False.elim ((Nat.not_lt_of_le lo) hi)
    | succ n ih =>
      simp only [Object.holes,Array.size_push] at hi
      rw [Object.holes,Array.getElem?_push]
      split
      · rfl
      · exact ih (by omega)
  · intro j hj
    exact (Object.holes_at (Array.getElem?_eq_some_iff.mp hj).choose n).trans hj
  · intro j b hb
    exact ⟨b.cells,(Object.holes_at (Array.getElem?_eq_some_iff.mp hb).choose n).trans hb⟩

end Changes
end Theseus.Logic.Indexed
