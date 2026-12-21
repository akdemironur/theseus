import Std

/-!
A word chooses the next element of the left stream on false and of the right
stream on true. Each stream keeps its own order. Distinct words may produce
equal output values when the streams contain repeated elements.
-/
namespace ProtocolCheck.Shuffle

private def initialRow : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (initialRow m).map (List.cons true)

private def extendRow (prev : Nat → List (List Bool)) : Nat → List (List Bool)
  | 0 => (prev 0).map (List.cons false)
  | m + 1 => (prev (m + 1)).map (List.cons false) ++
      (extendRow prev m).map (List.cons true)

/-- All schedules using n left choices and m right choices, false first.
Both dimensions use structural recursion for evaluation in the kernel. -/
def shuffles : Nat → Nat → List (List Bool)
  | 0 => initialRow
  | n + 1 => extendRow (shuffles n)

theorem shuffles_zero_zero : shuffles 0 0 = [[]] := rfl

theorem shuffles_zero_succ (m : Nat) :
    shuffles 0 (m + 1) = (shuffles 0 m).map (List.cons true) := rfl

theorem shuffles_succ_zero (n : Nat) :
    shuffles (n + 1) 0 = (shuffles n 0).map (List.cons false) := rfl

theorem shuffles_succ_succ (n m : Nat) :
    shuffles (n + 1) (m + 1) =
      (shuffles n (m + 1)).map (List.cons false) ++
      (shuffles (n + 1) m).map (List.cons true) := rfl

attribute [local simp] shuffles_zero_zero shuffles_zero_succ shuffles_succ_zero shuffles_succ_succ

theorem mem_iff (w : List Bool) (n m : Nat) :
    w ∈ shuffles n m ↔ w.count false = n ∧ w.count true = m := by
  induction w generalizing n m with
  | nil => cases n <;> cases m <;> simp
  | cons b w ih => cases b <;> cases n <;> cases m <;> simp [ih]

private theorem prepend_nodup (b : Bool) {ws : List (List Bool)} (h : ws.Nodup) :
    (ws.map (List.cons b)).Nodup := by
  unfold List.Nodup at h ⊢
  refine List.Pairwise.map (List.cons b) ?_ h
  intro x y hne eq
  exact hne (List.cons.inj eq).2

theorem nodup (n m : Nat) : (shuffles n m).Nodup := by
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => simp
    | succ m ih =>
      rw [shuffles_zero_succ]
      exact prepend_nodup true ih
  | succ n hn =>
    induction m with
    | zero =>
      rw [shuffles_succ_zero]
      exact prepend_nodup false (hn 0)
    | succ m hm =>
      rw [shuffles_succ_succ]
      refine List.nodup_append.mpr
        ⟨prepend_nodup false (hn (m + 1)), prepend_nodup true hm, ?_⟩
      intro x hx y hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      simp

/-- This gives a per-schedule check independent of the order of enumeration. -/
theorem multiplicity (w : List Bool) (n m : Nat) :
    (shuffles n m).count w = if w.count false = n ∧ w.count true = m then 1 else 0 := by
  rw [(nodup n m).count]
  simp only [mem_iff]

private def pascalRow (prev : Nat → Nat) : Nat → Nat
  | 0 => 1
  | m + 1 => prev (m + 1) + pascalRow prev m

/-- Pascal's recurrence for choosing n positions out of n + m. -/
def pascal : Nat → Nat → Nat
  | 0 => fun _ => 1
  | n + 1 => pascalRow (pascal n)

theorem pascal_zero (m : Nat) : pascal 0 m = 1 := rfl
theorem pascal_succ_zero (n : Nat) : pascal (n + 1) 0 = 1 := rfl
theorem pascal_succ_succ (n m : Nat) :
    pascal (n + 1) (m + 1) = pascal n (m + 1) + pascal (n + 1) m := rfl

theorem length (n m : Nat) : (shuffles n m).length = pascal n m := by
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => rfl
    | succ m ih => simp only [shuffles_zero_succ, List.length_map, ih, pascal_zero]
  | succ n hn =>
    induction m with
    | zero =>
      rw [shuffles_succ_zero, List.length_map, hn]
      cases n <;> rfl
    | succ m hm =>
      rw [shuffles_succ_succ, List.length_append, List.length_map, List.length_map,
        hn, hm, pascal_succ_succ]

theorem length_three : (shuffles 3 3).length = 20 := (length 3 3).trans (by rfl)
theorem length_six : (shuffles 6 6).length = 924 := (length 6 6).trans (by rfl)

end ProtocolCheck.Shuffle
