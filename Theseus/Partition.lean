namespace Theseus

variable {α : Type u}

/-- Route each occurrence to exactly one list, preserving source order
    in both. This applies equally to storage owners and cleanup actions. -/
inductive Separated (p : α → Bool) : List α → List α → List α → Prop where
  | nil : Separated p [] [] []
  | take {x : α} {xs yes no : List α} : p x = true → Separated p xs yes no →
      Separated p (x :: xs) (x :: yes) no
  | skip {x : α} {xs yes no : List α} : p x = false → Separated p xs yes no →
      Separated p (x :: xs) yes (x :: no)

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

theorem Separated.mem_selected (h : Separated p xs yes no) :
    x ∈ yes ↔ x ∈ xs ∧ p x = true := by
  rw [h.filters.1, List.mem_filter]

theorem Separated.mem_retained (h : Separated p xs yes no) :
    x ∈ no ↔ x ∈ xs ∧ p x = false := by
  simp [h.filters.2]

/-- Recombining the outputs preserves multiplicity, including duplicate
    actions. Nothing depends on deciding equality of list elements. -/
theorem Separated.perm (h : Separated p xs yes no) : (yes ++ no).Perm xs := by
  induction h with
  | nil => exact .nil
  | take _ _ ih => exact ih.cons _
  | skip _ _ ih => exact List.perm_middle.trans (ih.cons _)

end Theseus
