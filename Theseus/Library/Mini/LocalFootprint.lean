import Theseus.Library.Mini.LocalSite

/-! Every newly occupied block belongs to the declared local. All
remaining slots beyond the prior frontier have been retired. -/
namespace Theseus.Library.Mini

variable {f : Fresh} {m : Memory} {n : Int} {j : Nat} {b : Block}

theorem LocalEffect.cover_plan (h : LocalEffect f m f.planScope)
    (live : m.blocks[j]? = some (some b)) : f.plan.owns j ∨ f.bs[j]? = some (some b) := by
  by_cases prev : j < f.bs.size
  · exact .inr ((h.other j prev).symm.trans live)
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  rw [h.size] at lt
  have away : j ≠ f.bs.size+4 := by rintro rfl; cases h.retired.symm.trans live
  left
  simp only [Plan.owns,Fresh.plan]
  omega

theorem Created.cover (h : Created f m)
    (live : m.blocks[j]? = some (some b)) : f.site.owns j ∨ f.bs[j]? = some (some b) := by
  by_cases prev : j < f.bs.size
  · exact .inr ((h.other j prev).symm.trans live)
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  rw [h.size] at lt
  have away : j ≠ f.bs.size+5 := by rintro rfl; cases h.retired.symm.trans live
  left
  simp only [Site.owns,Fresh.site]
  omega

theorem LocalEffect.cover_local (h : LocalEffect f m f.trackedScope)
    (live : m.blocks[j]? = some (some b)) : (f.item n).owns j ∨ f.bs[j]? = some (some b) := by
  by_cases prev : j < f.bs.size
  · exact .inr ((h.other j prev).symm.trans live)
  have lt := (Array.getElem?_eq_some_iff.mp live).choose
  rw [h.size] at lt
  have away : j ≠ f.bs.size+4 := by rintro rfl; cases h.retired.symm.trans live
  have tail : j ≠ f.bs.size+3 := by rintro rfl; cases (h.extra rfl).symm.trans live
  left
  simp only [Item.owns,Fresh.item]
  omega

end Theseus.Library.Mini
