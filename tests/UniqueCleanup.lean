import Theseus.Library.Unique.DestroyMethod
import Theseus.Library.Unique.Leave
import Theseus.Library.Unique.Publish
import Theseus.Library.Unique.Links

open Theseus Theseus.Logic Theseus.Library.Unique
variable {m mid out : Memory} {j : Nat} {xs : List Item} {s : Site}

example : Destroy programB concrete := destroy_spec linkB

-- Releasing, then destroying the old handle, does not dispose of the
-- transferred object. It is still available for adoption.
example (old : concrete.live m s) (after : concrete.live mid s)
    (p : Library.Unique.Post m mid 2 (· = s.member) none) (d : Destroyed s none mid out)
    (h : Target m (some j)) : Target out (some j) := by
  have release := p.flow trivial (concrete.member old) (concrete.member after)
  have finish := d.flow trivial (concrete.private_blocks after)
  exact ((release.trans finish).old j h.bound).2.mpr ⟨h,by simp⟩

-- A second retirement of the original target is impossible.
example (a : Flow m mid [j]) (b : Flow mid out [j]) : False := by
  have no := (a.trans b).once
  simp at no

-- The actual old allocation has to appear exactly once in cleanup.
example (h : Cleared xs m out) (target : Target m (some j)) (owned : owns xs j) :
    (disposeList xs).count j = 1 ∧ ¬Target out (some j) :=
  ⟨h.once target owned, fun t => t.absent (h.expired j owned)⟩

-- A merely empty collection of permissions would not imply this result.
example (h : Cleared xs m out) (cover : ∀ (j : Nat) b, m.blocks[j]? = some (some b) → owns xs j) :
    ∀ (j : Nat) b, out.blocks[j]? ≠ some (some b) := h.empty cover
