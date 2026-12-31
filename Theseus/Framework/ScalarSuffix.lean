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

end Theseus.Framework.Buffer.Scalar
