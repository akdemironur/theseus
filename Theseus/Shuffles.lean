import Theseus.Sequencing

/-! Interleavings preserve order within each input strand. The generator
    needs no equality test, even when several occurrences look alike. -/

namespace Theseus

variable {α : Type u} {xs ys zs : List α} {xss : List (List α)}

/-- Either take x now, or first take one more element from the right.
    Separating the two recursions keeps both structurally decreasing. -/
private def weaveRow (x : α) (next : List α → List (List α)) : List α → List (List α)
  | [] => (next []).map (x :: ·)
  | y :: rest => (next (y :: rest)).map (x :: ·) ++ (weaveRow x next rest).map (y :: ·)

private def weaves : List α → List α → List (List α)
  | [] => fun ys => [ys]
  | x :: rest => weaveRow x (weaves rest)

def shuffles : List (List α) → List (List α)
  | [] => [[]]
  | xs :: rest => (shuffles rest).flatMap (weaves xs)

private theorem weave_sound (h : zs ∈ weaves xs ys) : Weave xs ys zs := by
  induction xs generalizing ys zs with
  | nil =>
    have he := List.mem_singleton.mp h
    clear h
    subst zs
    induction ys with
    | nil => exact .nil
    | cons _ _ ih => exact .right ih
  | cons x xs ih =>
    induction ys generalizing zs with
    | nil =>
      obtain ⟨_, hw, rfl⟩ := List.mem_map.mp h
      exact .left (ih hw)
    | cons y ys ih' =>
      rcases List.mem_append.mp h with hl | hr
      · obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hl
        exact .left (ih hw)
      · obtain ⟨_, hw, rfl⟩ := List.mem_map.mp hr
        exact .right (ih' hw)

private theorem weave_complete (h : Weave xs ys zs) : zs ∈ weaves xs ys := by
  induction h with
  | nil => exact .head _
  | @left xs ys zs x _ ih =>
    cases ys with
    | nil => exact List.mem_map.mpr ⟨_, ih, rfl⟩
    | cons => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_, ih, rfl⟩))
  | @right xs ys zs y _ ih =>
    cases xs with
    | nil =>
      obtain rfl := List.mem_singleton.mp ih
      exact .head _
    | cons => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))

@[simp] theorem mem_shuffles_iff : ys ∈ shuffles xss ↔ Shuffled xss ys := by
  induction xss generalizing ys with
  | nil =>
    rw [shuffles, List.mem_singleton]
    constructor
    · rintro rfl; exact .nil
    · intro h; cases h; rfl
  | cons xs rest ih =>
    rw [shuffles, List.mem_flatMap]
    constructor
    · rintro ⟨_, hs, hw⟩
      exact .cons (ih.mp hs) (weave_sound hw)
    · intro h
      cases h with
      | cons hs hw => exact ⟨_, ih.mpr hs, weave_complete hw⟩

end Theseus
