import Theseus.Framework.MutableVC
import Theseus.Framework.TransformCheck

/-! Relate executable example checks to the cell predicates in mutable
    contracts. These equivalences concern the output relation only. -/
namespace Theseus.Framework.Buffer.Mutable

variable {p : Int → Bool} {xs ys : List Int} {n : Nat}

private theorem dropCell (xs : List Int) (n j : Nat) :
    cell (xs.drop n) j = cell xs (n+j) := by
  simp only [cell, List.getElem?_drop]

theorem compact_iff :
    matchesCompact p xs ys n = true ↔
      ys.length = xs.length ∧ n ≤ xs.length ∧ ys.take n = xs.filter p ∧
      Each ys (fun j x => n ≤ j → x = cell xs j) := by
  rw [matchesCompact, decide_eq_true_eq]
  constructor
  · rintro ⟨len, bound, kept, tail⟩
    refine ⟨len, bound, kept, ?_⟩
    intro j _ hj
    have eq := congrArg (fun zs => cell zs (j-n)) tail
    simpa only [dropCell, Nat.add_sub_of_le hj] using eq
  · rintro ⟨len, bound, kept, tail⟩
    refine ⟨len, bound, kept, cell_ext (by simp only [List.length_drop, len]) ?_⟩
    intro j hj
    rw [List.length_drop] at hj
    rw [dropCell, dropCell]
    exact tail _ (by omega) (by omega)

private theorem allCells_iff :
    ys.all p = true ↔ ∀ j, j < ys.length → p (cell ys j) = true := by
  rw [List.all_eq_true]
  constructor
  · exact fun all _ hj => all _ (cell_mem hj)
  · intro every x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    simpa only [cell, List.getElem?_eq_getElem hj, Option.getD_some] using every j hj

theorem split_iff :
    matchesSplit p xs ys n = true ↔
      ys.length = xs.length ∧ n ≤ xs.length ∧ ys.Perm xs ∧
      Each ys (fun j x => (j < n → p x = true) ∧ (n ≤ j → p x = false)) := by
  simp only [matchesSplit, decide_eq_true_eq, allCells_iff, List.length_take, List.length_drop,
    dropCell, Bool.not_eq_true']
  constructor
  · rintro ⟨len, bound, perm, before, after⟩
    refine ⟨len, bound, perm, ?_⟩
    intro j hj
    constructor
    · intro h
      simpa only [cell, List.getElem?_take_of_lt h] using before j (by omega)
    · intro h
      simpa only [Nat.add_sub_of_le h] using after (j-n) (by omega)
  · rintro ⟨len, bound, perm, parts⟩
    refine ⟨len, bound, perm, ?_, ?_⟩
    · intro j hj
      have lt : j < n := by omega
      simpa only [cell, List.getElem?_take_of_lt lt] using (parts j (by omega)).1 lt
    · intro j hj
      exact (parts (n+j) (by omega)).2 (by omega)

end Theseus.Framework.Buffer.Mutable
