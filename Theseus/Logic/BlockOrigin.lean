import Theseus.Logic.Changes

/-! Trace a live block back through a call. An effect that publishes
storage must exclude new allocations at this index. A call with only
cell writes also preserves all other fields of the block. -/
namespace Theseus.Logic.Indexed
variable {m out : Memory} {j cost : Nat} {b : Block} {W : Nat → Prop}

theorem priorBlock (live : out.blocks[j]? = some (some b))
    (dead : m.blocks[j]? = some none → out.blocks[j]? = some none)
    (holes : m.blocks.size ≤ j → j < out.blocks.size → out.blocks[j]? = some none) :
    ∃ old, m.blocks[j]? = some (some old) := by
  have lt : j < m.blocks.size := Nat.lt_of_not_ge fun ge => by
    cases (holes ge (Array.getElem?_eq_some_iff.mp live).choose).symm.trans live
  have h := Array.getElem?_eq_getElem (xs := m.blocks) lt
  cases eq : m.blocks[j] with
  | none => cases (dead (h.trans (congrArg some eq))).symm.trans live
  | some old => exact ⟨old,h.trans (congrArg some eq)⟩

theorem Changes.origin (h : Changes m out cost W) (live : out.blocks[j]? = some (some b)) :
    ∃ old, m.blocks[j]? = some (some old) ∧ ∃ cells, b = {old with cells} := by
  obtain ⟨old,seen⟩ := priorBlock live (h.dead j) (h.retired j)
  obtain ⟨cells,eq⟩ := h.shape j old seen
  exact ⟨old,seen,cells,Option.some.inj (Option.some.inj (live.symm.trans eq))⟩

end Theseus.Logic.Indexed
