/-! Order-preserving separation, movement at a cleanup guard and interleaving. -/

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

/-- A logical first-guard decomposition. No equality test on actions is
    needed, even when several actions refer to the same object. -/
inductive GuardOrder (isGuard marked : α → Bool) : List α → List α → Prop where
  | noGuard {xs : List α} : (∀ x ∈ xs, isGuard x = false) →
      GuardOrder isGuard marked xs xs
  | split {before moved ordinary rest : List α} {g : α} :
      (∀ x ∈ before, isGuard x = false) → isGuard g = true →
      Separated marked before moved ordinary →
      GuardOrder isGuard marked (before ++ g :: rest) (ordinary ++ g :: (moved ++ rest))

inductive Weave : List α → List α → List α → Prop where
  | nil : Weave [] [] []
  | left {xs ys zs : List α} {x : α} : Weave xs ys zs → Weave (x :: xs) ys (x :: zs)
  | right {xs ys zs : List α} {y : α} : Weave xs ys zs → Weave xs (y :: ys) (y :: zs)

inductive Shuffled : List (List α) → List α → Prop where
  | nil : Shuffled [] []
  | cons {xss : List (List α)} {xs ys zs : List α} :
      Shuffled xss ys → Weave xs ys zs → Shuffled (xs :: xss) zs

end Theseus
