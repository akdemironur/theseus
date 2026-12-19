import Theseus.Logic.Int

/-! List invariant for reverse.cpp. The indices delimit the unprocessed
middle. Each iteration exchanges its two endpoints and consumes one pair.
The left index also counts the temporary slots used by completed swaps. -/

namespace Theseus.Library.Reverse
open Logic

variable {α : Type} {xs ys : List α} {i n : Nat}

def variant (i n : Nat) := (n - i) / 2

def Invariant (xs ys : List α) (i n : Nat) : Prop :=
  ∃ left mid right : List α,
    xs = left ++ mid ++ right ∧
    ys = right.reverse ++ mid ++ left.reverse ∧
    left.length = i ∧ right.length = i ∧ n = i + mid.length

theorem Invariant.start (xs : List α) : Invariant xs xs 0 xs.length :=
  ⟨[], xs, [], by simp⟩

theorem Invariant.bounds (h : Invariant xs ys i n) :
    ys.length = xs.length ∧ i ≤ n ∧ i + n = xs.length ∧
    i + variant i n = xs.length / 2 := by
  obtain ⟨a,b,c,rfl,rfl,ha,hc,rfl⟩ := h
  simp only [List.length_append, List.length_reverse, variant]
  omega

theorem Invariant.exit (h : Invariant xs ys i n) (done : variant i n = 0) :
    ys = xs.reverse := by
  obtain ⟨a,b,c,rfl,rfl,ha,hc,rfl⟩ := h
  unfold variant at done
  have middle : b.reverse = b := by
    cases b with
    | nil => rfl
    | cons x rest =>
      cases rest with
      | nil => rfl
      | cons y more => simp at done; omega
  simp [middle]

private theorem ends (b : List α) (long : 2 ≤ b.length) :
    ∃ x m y, b = x :: (m ++ [y]) := by
  cases b with
  | nil => simp at long
  | cons x rest =>
    cases eq : rest.reverse with
    | nil => simp at eq; simp [eq] at long
    | cons y m =>
      have h := congrArg List.reverse eq
      simp only [List.reverse_reverse, List.reverse_cons] at h
      exact ⟨x, m.reverse, y, by rw [h]⟩

private theorem split_reads (a b c : List α) (x y : α) :
    (a ++ x :: (b ++ y :: c))[a.length]? = some x ∧
    (a ++ x :: (b ++ y :: c))[a.length + 1 + b.length]? = some y := by
  constructor
  · rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [List.getElem?_append_right (by omega),
        show a.length + 1 + b.length - a.length = b.length + 1 by omega,
        List.getElem?_cons_succ, List.getElem?_append_right (Nat.le_refl _)]
    simp

private theorem swap_ends (a b c : List α) (x y : α) :
    ((a ++ x :: (b ++ y :: c)).set a.length y).set (a.length + 1 + b.length) x =
      a ++ y :: (b ++ x :: c) := by
  rw [List.set_append_right _ _ (Nat.le_refl _), Nat.sub_self, List.set_cons_zero,
      List.set_append_right _ _ (by omega),
      show a.length + 1 + b.length - a.length = b.length + 1 by omega,
      List.set_cons_succ, List.set_append_right _ _ (Nat.le_refl _)]
  simp

theorem Invariant.step (h : Invariant xs ys i n) (active : 0 < variant i n) :
    i < n - 1 ∧ n - 1 < ys.length ∧ variant (i+1) (n-1) + 1 = variant i n ∧
    ∃ x y, ys[i]? = some x ∧ ys[n-1]? = some y ∧
      Invariant xs ((ys.set i y).set (n-1) x) (i+1) (n-1) := by
  have bounds := h.bounds
  unfold variant at *
  refine ⟨by omega, by omega, by omega, ?_⟩
  obtain ⟨a,b,c,rfl,rfl,ha,hc,rfl⟩ := h
  obtain ⟨x,m,y,rfl⟩ := ends b (by omega)
  have index : i + (x :: (m ++ [y])).length - 1 = i + 1 + m.length := by simp; omega
  rw [index]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  have read := split_reads c.reverse m a.reverse x y
  have swap := swap_ends c.reverse m a.reverse x y
  rw [List.length_reverse,hc] at read swap
  refine ⟨x,y,read.1,read.2,a ++ [x],m,y :: c,?_,?_,?_,?_,rfl⟩
  · simp
  · rw [swap]
    simp
  · simp [ha]
  · simp [hc]

/-- Evaluate the guard without truncating the signed subtraction at zero. -/
theorem Invariant.test_arithmetic (h : Invariant xs ys i n)
    (limit : xs.length ≤ 2147483647) :
    integerOp .int "-" n 1 = .ok (.num (↑n - 1)) ∧
    integerOp .int "<" i (↑n - 1) = .ok (boolean (decide (0 < variant i n))) := by
  have := h.bounds
  refine ⟨arithmetic_int (by unfold Fits; omega), ?_⟩
  change Except.ok (boolean (decide ((i : Int) < ↑n - 1))) = _
  simp only [show (i : Int) < ↑n - 1 ↔ 0 < variant i n by unfold variant; omega]

theorem Invariant.step_arithmetic (h : Invariant xs ys i n)
    (limit : xs.length ≤ 2147483647) (active : 0 < variant i n) :
    integerOp .int "-" n 1 = .ok (.num ↑(n - 1)) ∧
    integerOp .int "+" i 1 = .ok (.num ↑(i + 1)) := by
  have := h.bounds
  have := (h.step active).1
  rw [Int.natCast_sub (by omega), Int.natCast_add]
  exact ⟨arithmetic_int (by unfold Fits; omega), arithmetic_int (by unfold Fits; omega)⟩

end Theseus.Library.Reverse
