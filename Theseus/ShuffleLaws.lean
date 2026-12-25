import Theseus.Shuffles

namespace Theseus

variable {α : Type u} {xs ys zs : List α} {xss : List (List α)}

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
