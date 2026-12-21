import Std

/-! Equations for finite arrays represented by lists. Reads in the execution
semantics still require a bound. The default only makes formulas total. -/

namespace Theseus.Framework.Buffer.Mutable

def cell (xs : List Int) (i : Nat) : Int := xs[i]?.getD 0

variable {xs ys : List Int} {i j : Nat} {x : Int}

theorem cell_eq (h : i < xs.length) : xs[i]? = some (cell xs i) := by
  simp [cell, List.getElem?_eq_getElem h]

theorem cell_mem (h : i < xs.length) : cell xs i ∈ xs :=
  List.mem_of_getElem? (cell_eq h)

theorem cell_ext (len : xs.length = ys.length)
    (same : ∀ i, i < xs.length → cell xs i = cell ys i) : xs = ys := by
  apply List.ext_getElem len
  intro i h k
  simpa [cell, List.getElem?_eq_getElem h, List.getElem?_eq_getElem k] using same i h

@[simp] theorem cell_set (h : i < xs.length) :
    cell (xs.set i x) j = if i = j then x else cell xs j := by
  by_cases e : i = j
  · subst j
    simp [cell, List.getElem?_set_self h]
  · simp [cell, e]

@[simp] theorem cell_reverse (h : i < xs.length) :
    cell xs.reverse i = cell xs (xs.length - 1 - i) := by
  unfold cell
  rw [List.getElem?_reverse h]

/-- Copying a cell preserves its source even if the two indices coincide. -/
theorem getElem?_set_cell (h : i < xs.length) (k : j < xs.length) :
    (xs.set i (cell xs j))[j]? = some (cell xs j) := by
  rw [cell_eq (by simpa using k), cell_set h, ite_self]

theorem perm_exchange (h : i < xs.length) (k : j < xs.length) :
    ((xs.set i (cell xs j)).set j (cell xs i)).Perm xs := by
  simpa [cell, List.getElem?_eq_getElem h, List.getElem?_eq_getElem k] using List.set_set_perm h k

theorem take_set_append (h : i < xs.length) :
    (xs.set i x).take (i + 1) = xs.take i ++ [x] := by
  rw [List.take_add_one, List.take_set_of_le (Nat.le_refl i), List.getElem?_set_self h]
  rfl

theorem take_succ_cell (h : i < xs.length) :
    xs.take (i + 1) = xs.take i ++ [cell xs i] := by
  rw [List.take_add_one, cell_eq h]
  rfl

theorem filter_take_succ (pred : Int → Bool) (h : i < xs.length) :
    (xs.take (i + 1)).filter pred =
      if pred (cell xs i) then (xs.take i).filter pred ++ [cell xs i]
      else (xs.take i).filter pred := by
  rw [take_succ_cell h, List.filter_append]
  split <;> simp_all

theorem length_filter_take_le (pred : Int → Bool) :
    ((xs.take i).filter pred).length ≤ i :=
  Nat.le_trans (List.length_filter_le pred _) (List.length_take_le i xs)

theorem length_filter_take_lt (pred : Int → Bool) (h : i < xs.length) :
    ((xs.take i).filter pred).length < xs.length :=
  Nat.lt_of_le_of_lt (length_filter_take_le pred) h

end Theseus.Framework.Buffer.Mutable
