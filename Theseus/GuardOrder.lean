import Theseus.Partition

namespace Theseus

variable {α : Type u}

/-- [except.ctor]/3. The first rollback guard delimits the cleanup actions
    under consideration. Move marked actions behind it, preserving both
    subsequences and every action in the older suffix. -/
def orderGuard (isGuard marked : α → Bool) (xs : List α) : List α :=
  match xs.dropWhile (not ∘ isGuard) with
  | [] => xs
  | g :: rest =>
    let (moved, ordinary) := (xs.takeWhile (not ∘ isGuard)).partition marked
    ordinary ++ g :: (moved ++ rest)

/-- A logical first-guard decomposition. No equality test on actions is
    needed, even when several actions refer to the same object. -/
inductive GuardOrder (isGuard marked : α → Bool) : List α → List α → Prop where
  | noGuard {xs : List α} : (∀ x ∈ xs, isGuard x = false) →
      GuardOrder isGuard marked xs xs
  | split {before moved ordinary rest : List α} {g : α} :
      (∀ x ∈ before, isGuard x = false) → isGuard g = true →
      Separated marked before moved ordinary →
      GuardOrder isGuard marked (before ++ g :: rest) (ordinary ++ g :: (moved ++ rest))

variable {isGuard marked : α → Bool} {xs ys before rest : List α} {g : α}

theorem orderGuard_noGuard (clear : ∀ x ∈ xs, isGuard x = false) :
    orderGuard isGuard marked xs = xs := by
  have h : ∀ x ∈ xs, (not ∘ isGuard) x = true := by simpa using clear
  have drop : xs.dropWhile (not ∘ isGuard) = [] := by
    simpa using List.dropWhile_append_of_pos (l₂ := []) h
  rw [orderGuard, drop]

theorem orderGuard_split (clear : ∀ x ∈ before, isGuard x = false)
    (stop : isGuard g = true) :
    orderGuard isGuard marked (before ++ g :: rest) =
      before.filter (not ∘ marked) ++ g :: (before.filter marked ++ rest) := by
  have h : ∀ x ∈ before, (not ∘ isGuard) x = true := by simpa using clear
  rw [orderGuard, List.dropWhile_append_of_pos h, List.takeWhile_append_of_pos h]
  simp [stop, List.partition_eq_filter_filter]

theorem guardOrder_iff :
    GuardOrder isGuard marked xs ys ↔ orderGuard isGuard marked xs = ys := by
  constructor
  · intro h
    cases h with
    | noGuard clear => exact orderGuard_noGuard clear
    | split clear stop sep => rw [orderGuard_split clear stop, sep.filters.1, sep.filters.2]
  · rintro rfl
    have clear : ∀ x ∈ xs.takeWhile (not ∘ isGuard), isGuard x = false := by
      simpa using List.all_eq_true.mp (List.all_takeWhile (l := xs) (p := not ∘ isGuard))
    have whole := List.takeWhile_append_dropWhile (l := xs) (p := not ∘ isGuard)
    cases h : xs.dropWhile (not ∘ isGuard) with
    | nil =>
      rw [h, List.append_nil] at whole
      rw [whole] at clear
      rw [orderGuard_noGuard clear]
      exact .noGuard clear
    | cons g rest =>
      have stop : isGuard g = true := by
        have head := List.head_dropWhile_not (not ∘ isGuard) (l := xs) (by simp [h])
        simpa [h] using head
      rw [h] at whole
      rw [← whole, orderGuard_split clear stop]
      exact .split clear stop (separated_iff.mpr List.partition_eq_filter_filter)

/-- Reordering retains every occurrence, including the guard itself. -/
theorem GuardOrder.perm (h : GuardOrder isGuard marked xs ys) : ys.Perm xs := by
  cases h with
  | noGuard => exact .refl _
  | @split before moved ordinary rest g _ _ sep =>
    have grouped := (List.perm_append_comm.trans sep.perm).append_right (g :: rest)
    rw [List.append_assoc] at grouped
    exact (List.perm_middle.symm.append_left ordinary).trans grouped

theorem GuardOrder.unmarked (h : GuardOrder isGuard marked xs ys)
    (none : ∀ x ∈ xs, marked x = false) : ys = xs := by
  cases h with
  | noGuard => rfl
  | @split before moved ordinary rest g _ _ sep =>
    have clear : ∀ x ∈ before, marked x = false := fun x hx =>
      none x (List.mem_append_left _ hx)
    have empty : before.filter marked = [] := List.filter_eq_nil_iff.mpr (by simpa using clear)
    have all : before.filter (not ∘ marked) = before := List.filter_eq_self.mpr (by simpa using clear)
    rw [sep.filters.1, sep.filters.2, empty, all, List.nil_append]

theorem orderGuard_noMarks (none : ∀ x ∈ xs, marked x = false) :
    orderGuard isGuard marked xs = xs :=
  (guardOrder_iff.mpr rfl).unmarked none

end Theseus
