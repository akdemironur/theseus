import Theseus.Library.Unique.Release
import Theseus.Library.Unique.Reset

/-! Transfer between two distinct objects. Clear the source first.
In the destination, consume the old target then install the released one. -/
namespace Theseus.Library.Unique
open Logic Logic.Indexed

def assignMem (m : Memory) (s d : Site) (q r : Point) :=
  Method.padded (set (dispose (set m d r none) q) s q r) 5

variable {m : Memory} {s d : Site} {q r : Point}

theorem Target.update (h : Target m q) (l : Layout m d) (r v : Point) : Target (set m d r v) q := by
  refine h.transport ?_
  intro j eq _
  subst q
  have diff : d.member ≠ j := fun e => l.outside h (.inr e.symm)
  simp [set,put,Site.field,diff]

theorem Ready.frame (h : Ready m s q) (l : Layout m d) (ne : s.root ≠ d.root)
    (r v : Point) : Ready (set m d r v) s q := by
  apply h.transport (out := set m d r v) h.runtime
  intro j _ target
  have diff : d.member ≠ j := by
    intro eq
    rcases target with own|rfl
    · exact h.layout.separate l ne own (.inr eq.symm)
    · exact l.outside h.target (.inr eq.symm)
  simp [set,put,Site.field,diff]

theorem Ready.frame_dispose (h : Ready m s none) (old : Target m q) :
    Ready (dispose m q) s none := by
  apply h.transport (dispose_runtime h.runtime q)
  rintro j _ (own|eq)
  · apply dispose_other
    rintro rfl
    exact h.layout.outside old own
  · cases eq

theorem assign_ready (dst : Ready m s q) (src : Ready m d r) (ne : s.root ≠ d.root)
    (apart : ∀ j, q = some j → r ≠ some j) :
    Ready (assignMem m s d q r) s r ∧ Ready (assignMem m s d q r) d none := by
  have empty := src.write (r := none) trivial
  have before := dst.frame src.layout ne r none
  have incoming := src.target.update src.layout r none
  refine ⟨(reset_ready before incoming apart).padded 3,?_⟩
  have retained := empty.frame_dispose before.target
  exact (retained.frame before.disposed_layout (Ne.symm ne) q r).padded 5

theorem assign_post (dst : Ready m s q) (src : Ready m d r) (ne : s.root ≠ d.root) :
    Post m (assignMem m s d q r) 5 (fun j => j = s.member ∨ j = d.member) q := by
  let W := fun j => j = s.member ∨ j = d.member
  let before := set m d r none
  let after := set (dispose before q) s q r
  have updated := dst.frame src.layout ne r none
  have first : Changes m before 0 W := Changes.write src.cell _ (.inr rfl)
  have next : Changes (dispose before q) (Method.padded after 5) 5 W :=
    (Changes.write (W := W) updated.disposed_cell (ptr r) (.inl rfl)).trans (Changes.holes _ 5 W)
  have excluded : ∀ j, W j → q ≠ some j := by
    rintro j (e|e)
    · exact dst.not_owned j (.inr e)
    · rintro rfl
      exact src.layout.outside dst.target (.inr e)
  have post := after_dispose updated.target excluded next
  have size : before.blocks.size = m.blocks.size := first.size
  refine ⟨post.scopes.trans first.scopes,post.size.trans (by rw [size]),?_,?_,post.freed,?_⟩
  · intro j lt nw np
    exact (post.other _ (size.symm ▸ lt) nw np).trans (first.same _ lt nw)
  · rw [← size]
    exact post.retired
  · intro j b write hb
    obtain ⟨cells,hb'⟩ := first.shape j b hb
    exact post.changed j {b with cells} write hb'

end Theseus.Library.Unique
