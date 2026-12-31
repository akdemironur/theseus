import Theseus.Framework.ScalarLaws

/-! Forward scans can track the distance from the last match or the
    exclusive end of the prefix through it. With no match the distance
    is the whole length and the endpoint is zero. -/
namespace Theseus.Framework.Buffer.Scalar

variable {α : Type}

theorem sinceLastBound (xs : List α) (p : α → Bool) :
    xs.reverse.findIdx p ≤ xs.length := by
  simpa only [List.length_reverse] using (List.findIdx_le_length (xs := xs.reverse) (p := p))

theorem sinceLastPrefix (xs : List α) (p : α → Bool) (i : Nat) :
    (xs.take i).reverse.findIdx p ≤ i :=
  Nat.le_trans (sinceLastBound _ _) (List.length_take_le i xs)

theorem sinceLastStep (xs : List α) (p : α → Bool) {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).reverse.findIdx p =
      if p xs[i] then 0 else (xs.take i).reverse.findIdx p + 1 := by
  rw [List.take_succ_eq_append_getElem h, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.findIdx_cons]

theorem lastEndBound (xs : List α) (p : α → Bool) :
    xs.length - xs.reverse.findIdx p ≤ xs.length :=
  Nat.sub_le _ _

theorem lastEndPrefix (xs : List α) (p : α → Bool) (i : Nat) :
    (xs.take i).length - (xs.take i).reverse.findIdx p ≤ i :=
  Nat.le_trans (lastEndBound _ _) (List.length_take_le i xs)

theorem lastEndStep (xs : List α) (p : α → Bool) {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).length - (xs.take (i+1)).reverse.findIdx p =
      if p xs[i] then i+1 else (xs.take i).length - (xs.take i).reverse.findIdx p := by
  rw [sinceLastStep xs p h, List.length_take_of_le h, List.length_take_of_le (Nat.le_of_lt h)]
  split
  · rfl
  · exact Nat.succ_sub_succ ..

/-- Convert the exclusive endpoint to a signed index before subtracting
    one. An empty prefix and a prefix without a hit both yield −1. -/
theorem lastIndexFits (xs : List α) (p : α → Bool) (limit : xs.length ≤ 2147483647) :
    Logic.Fits (((xs.length - xs.reverse.findIdx p : Nat) : Int) - 1) := by
  unfold Logic.Fits
  have := lastEndBound xs p
  omega

theorem lastIndexStep (xs : List α) (p : α → Bool) {i : Nat} (h : i < xs.length) :
    (((xs.take (i+1)).length - (xs.take (i+1)).reverse.findIdx p : Nat) : Int) - 1 =
      if p xs[i] then (i : Int)
      else (((xs.take i).length - (xs.take i).reverse.findIdx p : Nat) : Int) - 1 := by
  rw [lastEndStep xs p h]
  split <;> omega

/-- Each sample has a predecessor. For the first sample this is the
    caller's seed. The final sample has no successor in this slice. -/
theorem transitionBound (xs : List α) (seed : α) (p : α × α → Bool) :
    ((seed :: xs).zip xs).countP p ≤ xs.length := by
  exact Nat.le_trans List.countP_le_length (by simp)

theorem transitionPrefix (xs : List α) (seed : α) (p : α × α → Bool) (i : Nat) :
    ((seed :: xs.take i).zip (xs.take i)).countP p ≤ i :=
  Nat.le_trans (transitionBound _ _ _) (List.length_take_le i xs)

theorem previousStep (xs : List α) (seed : α) {i : Nat} (h : i < xs.length) :
    (xs.take (i+1)).getLastD seed = xs[i] := by
  rw [List.take_succ_eq_append_getElem h, List.getLastD_eq_getLast?, List.getLast?_append]
  rfl

private theorem transitionAppend (xs : List α) (seed x : α) (p : α × α → Bool) :
    ((seed :: (xs ++ [x])).zip (xs ++ [x])).countP p =
      ((seed :: xs).zip xs).countP p + if p (xs.getLastD seed, x) then 1 else 0 := by
  induction xs generalizing seed with
  | nil => simp
  | cons a xs ih =>
    simp only [List.cons_append, List.zip_cons_cons, List.countP_cons, List.getLastD_cons]
    rw [ih a, Nat.add_right_comm]

theorem transitionStep (xs : List α) (seed : α) (p : α × α → Bool) {i : Nat} (h : i < xs.length) :
    ((seed :: xs.take (i+1)).zip (xs.take (i+1))).countP p =
      ((seed :: xs.take i).zip (xs.take i)).countP p +
        if p ((xs.take i).getLastD seed, xs[i]) then 1 else 0 := by
  rw [List.take_succ_eq_append_getElem h, transitionAppend]

/-- An integer flag can summarize a prefix by existence or universality.
    The empty universal prefix already has value one. -/
theorem flagBound (b : Bool) : b.toNat ≤ 1 := by cases b <;> decide

theorem anyStep (xs : List α) (p : α → Bool) {i : Nat} (h : i < xs.length) :
    ((xs.take (i+1)).any p).toNat =
      if p xs[i] then 1 else ((xs.take i).any p).toNat := by
  rw [List.take_succ_eq_append_getElem h, List.any_append, List.any_cons]
  cases p xs[i] <;> simp

theorem allStep (xs : List α) (p : α → Bool) {i : Nat} (h : i < xs.length) :
    ((xs.take (i+1)).all p).toNat =
      if p xs[i] then ((xs.take i).all p).toNat else 0 := by
  rw [List.take_succ_eq_append_getElem h, List.all_append, List.all_cons]
  cases p xs[i] <;> simp

end Theseus.Framework.Buffer.Scalar
