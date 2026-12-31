import Theseus.Framework.TransformExamples

/-! Consequences of the keyed mutable postconditions for a returned slice.
    The count is determined even when the order within a partition is free. -/
namespace Theseus.Framework.Buffer.Mutable

variable {p : Int → Bool} {xs ys : List Int} {n : Nat}

theorem compact_boundary (len : ys.length = xs.length) (bound : n ≤ xs.length)
    (kept : ys.take n = xs.filter p) : n = (xs.filter p).length := by
  rw [← kept, List.length_take, len, Nat.min_eq_left bound]

theorem compact_output (len : ys.length = xs.length) (bound : n ≤ xs.length)
    (kept : ys.take n = xs.filter p)
    (tail : Each ys (fun j x => n ≤ j → x = cell xs j)) :
    ys = xs.filter p ++ xs.drop n := by
  have ok := compact_iff.mpr ⟨len, bound, kept, tail⟩
  rw [matchesCompact, decide_eq_true_eq] at ok
  rw [← kept, ← ok.2.2.2, List.take_append_drop]

theorem split_prefix (bound : n ≤ xs.length) (perm : ys.Perm xs)
    (parts : Each ys (fun j x => (j < n → p x = true) ∧ (n ≤ j → p x = false))) :
    (ys.take n).Perm (xs.filter p) := by
  have ok := split_iff.mpr ⟨perm.length_eq, bound, perm, parts⟩
  rw [matchesSplit, decide_eq_true_eq] at ok
  obtain ⟨_, _, _, before, after⟩ := ok
  have keep := List.filter_eq_self.mpr (List.all_eq_true.mp before)
  have drop : (ys.drop n).filter p = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    simpa using List.all_eq_true.mp after x hx
  have eq : ys.filter p = ys.take n := by
    conv => lhs; rw [← List.take_append_drop n ys, List.filter_append, keep, drop, List.append_nil]
  rw [← eq]
  exact perm.filter p

theorem split_boundary (bound : n ≤ xs.length) (perm : ys.Perm xs)
    (parts : Each ys (fun j x => (j < n → p x = true) ∧ (n ≤ j → p x = false))) :
    n = (xs.filter p).length := by
  rw [← (split_prefix bound perm parts).length_eq, List.length_take, perm.length_eq,
    Nat.min_eq_left bound]

/-- A single cell on either side can take *any* value present on that
    side. A valid partition may permute equal-side elements. -/
theorem split_cell (bound : n ≤ xs.length) (perm : ys.Perm xs)
    (parts : Each ys (fun j x => (j < n → p x = true) ∧ (n ≤ j → p x = false)))
    {j : Nat} (hj : j < xs.length) :
    cell ys j ∈ (if j < (xs.filter p).length then xs.filter p else xs.filter (!p ·)) := by
  have hy : j < ys.length := by rwa [perm.length_eq]
  have mem := perm.mem_iff.mp (cell_mem hy)
  rw [← split_boundary bound perm parts]
  split
  · exact List.mem_filter.mpr ⟨mem, (parts j hy).1 ‹j < n›⟩
  · exact List.mem_filter.mpr ⟨mem, by simp [(parts j hy).2 (by omega)]⟩

end Theseus.Framework.Buffer.Mutable
