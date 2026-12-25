import Theseus.Sequencing

namespace Theseus

variable {α : Type u}

variable {p : α → Bool} {xs yes no : List α} {x : α}

theorem Separated.filters (h : Separated p xs yes no) :
    yes = xs.filter p ∧ no = xs.filter (not ∘ p) := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | take hx _ ih | skip hx _ ih => simp [hx, ih.1, ih.2]

theorem separated_iff : Separated p xs yes no ↔ xs.partition p = (yes, no) := by
  rw [List.partition_eq_filter_filter]
  constructor
  · intro h
    rw [h.filters.1, h.filters.2]
  · intro h
    cases h
    induction xs with
    | nil => exact .nil
    | cons x xs ih =>
      cases hx : p x with
      | false => simpa [List.filter_cons, hx] using Separated.skip hx ih
      | true => simpa [List.filter_cons, hx] using Separated.take hx ih

end Theseus
