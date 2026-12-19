import DynamicState

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

/-- Replace only the live integer. The member retains its exact address. -/
def overwrite (m : Memory) (j : Nat) (y x : Int) : Memory :=
  put m ⟨j,0⟩ (Fresh.scalar y) (.num x)

variable {m : Memory} {a : Item} {j : Nat} {y : Int}

theorem Ready.payloadSlot (h : Ready m a) (old : a.model = some (j,y)) :
    Slot m ⟨j,0⟩ (Fresh.scalar y) 0 .int .live (.num y) := by
  obtain ⟨nz,entry⟩ := h.payload j y old
  exact ⟨nz,entry,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,h.runtime⟩

theorem Ready.rewritePayload (h : Ready m a) (old : a.model = some (j,y)) (x : Int) :
    Update m a (padded (overwrite m j y x) 2) {a with model := some (j,x)} 2 := by
  let mid := overwrite m j y x
  let b : Item := {a with model := some (j,x)}
  have loc : point a = some j := by simp [point,old]
  have samePointer : ptr b = ptr a := by simp [ptr,point,b,old]
  have cell := h.payloadSlot old
  have entry : mid.blocks[j]? = some (some (Fresh.scalar x)) :=
    (cell.after (w := .num x) trivial).present
  have size : mid.blocks.size = m.blocks.size := by simp [mid,overwrite,put]
  have untouched : ∀ k, j ≠ k → mid.blocks[k]? = m.blocks[k]? :=
    fun _ ne => Array.getElem?_setIfInBounds_ne ne
  have apart : ∀ k, ScalarMember.owns (site a) k → j ≠ k := by
    intro k own e
    exact h.live.excludes h.lease own (loc.trans (congrArg some e))
  have live : Ready mid b := by
    refine ⟨?_,(untouched 0 cell.nz).trans h.zero,?_⟩
    · rw [samePointer]
      exact ⟨h.live.root,h.live.before,
        (untouched _ (apart _ (.inl rfl))).trans h.live.header,
        h.live.cell.transport (untouched _ (apart _ (.inr rfl))) h.runtime⟩
    · intro k z eq
      change some (j,x) = some (k,z) at eq
      cases eq
      exact ⟨cell.nz,entry⟩
  have footprint : shape.owned b = shape.owned a := by simp [Class.Shape.owned,shape,b,old]
  have same : ∀ k, ledger.book.owns [b] k ↔ ledger.book.owns [a] k := by
    intro k
    simp only [owned,footprint]
  have patch := live.steady 2
  refine ⟨rfl,⟨patch.live,?_,?_,?_,?_⟩,?_⟩
  · exact patch.size.trans (congrArg (· + 2) size)
  · intro k lt miss
    have ne : j ≠ k := fun e =>
      miss (owned.mpr (inside.mpr (.inr (loc.trans (congrArg some e)))))
    exact (patch.idle k (size.symm ▸ lt) (mt (same k).mp miss)).trans (untouched k ne)
  · exact fun k own => .inl ((same k).mpr own)
  · exact fun k v ge pres => patch.added k v (size.symm ▸ ge) pres
  · intro k own
    exact .inl (owned.mp ((same k).mp (owned.mpr own)))

end Transfer.Dynamic
