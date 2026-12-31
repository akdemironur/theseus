import Theseus.Framework.ScalarLaws

/-! Prefix folds that select a signed seed or an element of the view. -/
namespace Theseus.Framework.Buffer.Scalar
open Logic

theorem foldStep (xs : List Int) (op : Int → Int → Int) (seed : Int)
    {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).foldl op seed = op ((xs.take i).foldl op seed) xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.foldl_append]
  rfl

private theorem foldSelectFits (op : Int → Int → Int)
    (pick : ∀ a b, op a b = a ∨ op a b = b)
    (xs : List Int) (seed : Int) (initial : Fits seed) (items : ∀ x ∈ xs, Fits x) :
    Fits (xs.foldl op seed) := by
  induction xs generalizing seed with
  | nil => exact initial
  | cons a xs ih =>
    rw [List.foldl_cons]
    apply ih
    · rcases pick seed a with left | right
      · rwa [left]
      · rw [right]; exact items a (by simp)
    · intro x hx
      exact items x (List.mem_cons_of_mem _ hx)

theorem foldMaxFits (xs : List Int) (seed : Int) (initial : Fits seed) (items : ∀ x ∈ xs, Fits x) :
    Fits (xs.foldl max seed) :=
  foldSelectFits max (by intro a b; rw [Int.max_def]; split <;> simp) xs seed initial items

theorem foldMinFits (xs : List Int) (seed : Int) (initial : Fits seed) (items : ∀ x ∈ xs, Fits x) :
    Fits (xs.foldl min seed) :=
  foldSelectFits min (by intro a b; rw [Int.min_def]; split <;> simp) xs seed initial items

end Theseus.Framework.Buffer.Scalar
