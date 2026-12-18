/-! Interleavings preserve order within each input strand. The generator
    needs no equality test, even when several occurrences look alike. -/

namespace Theseus

variable {α : Type u} {xs ys zs : List α} {xss : List (List α)}

inductive Weave : List α → List α → List α → Prop where
  | nil : Weave [] [] []
  | left {xs ys zs : List α} {x : α} : Weave xs ys zs → Weave (x :: xs) ys (x :: zs)
  | right {xs ys zs : List α} {y : α} : Weave xs ys zs → Weave xs (y :: ys) (y :: zs)

inductive Shuffled : List (List α) → List α → Prop where
  | nil : Shuffled [] []
  | cons {xss : List (List α)} {xs ys zs : List α} :
      Shuffled xss ys → Weave xs ys zs → Shuffled (xs :: xss) zs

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

theorem Weave.perm (h : Weave xs ys zs) : zs.Perm (xs ++ ys) := by
  induction h with
  | nil => exact .refl _
  | left _ ih => exact .cons _ ih
  | right _ ih => exact (ih.cons _).trans List.perm_middle.symm

theorem Shuffled.perm (h : Shuffled xss ys) : ys.Perm xss.flatten := by
  induction h with
  | nil => exact .refl _
  | cons _ hw ih => exact hw.perm.trans (ih.append_left _)

theorem Weave.symm (h : Weave xs ys zs) : Weave ys xs zs := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

private theorem Weave.filter_left (h : Weave xs ys zs) (p : α → Bool)
    (skip : ys.filter p = []) : zs.filter p = xs.filter p := by
  induction h with
  | nil => rfl
  | left _ ih => simp only [List.filter_cons, ih skip]
  | @right _ _ _ y _ ih =>
    rw [List.filter_cons] at skip ⊢
    split at skip
    · contradiction
    · simp_all

/-- If p marks precisely one strand, reading the marked events from a
    schedule recovers that strand in its original order. -/
theorem Shuffled.project {before after : List (List α)}
    (h : Shuffled (before ++ xs :: after) ys) (p : α → Bool)
    (keep : xs.filter p = xs) (skip : (before ++ after).flatten.filter p = []) :
    ys.filter p = xs := by
  induction before generalizing ys with
  | nil =>
    cases h with
    | cons hs hw =>
      have empty := hs.perm.filter p
      rw [List.nil_append] at skip
      rw [skip] at empty
      exact (hw.filter_left p empty.eq_nil).trans keep
  | cons _ _ ih =>
    cases h with
    | cons hs hw =>
      simp only [List.cons_append, List.flatten_cons, List.filter_append, List.append_eq_nil_iff] at skip
      exact (hw.symm.filter_left p skip.1).trans (ih hs skip.2)

end Theseus
