import Theseus.GuardOrder

namespace Theseus

variable {α : Type u}

variable {p : α → Bool} {xs yes no : List α} {x : α}

theorem Separated.mem_selected (h : Separated p xs yes no) :
    x ∈ yes ↔ x ∈ xs ∧ p x = true := by
  rw [h.filters.1, List.mem_filter]

theorem Separated.mem_retained (h : Separated p xs yes no) :
    x ∈ no ↔ x ∈ xs ∧ p x = false := by
  simp [h.filters.2]

/-- Recombining the outputs preserves multiplicity, including duplicate
    actions. Nothing depends on deciding equality of list elements. -/
theorem Separated.perm (h : Separated p xs yes no) : (yes ++ no).Perm xs := by
  induction h with
  | nil => exact .nil
  | take _ _ ih => exact ih.cons _
  | skip _ _ ih => exact List.perm_middle.trans (ih.cons _)

variable {isGuard marked : α → Bool} {xs ys before rest : List α} {g : α}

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

variable {β : Type v} {guardA markedA : α → Bool} {guardB markedB : β → Bool}

/-- Projecting away entries preserves both subsequences when each
    retained entry has the same mark as its source. -/
theorem Separated.filterMap {yes no : List α} (h : Separated markedA xs yes no)
    (f : α → Option β) (marks : ∀ x y, f x = some y → markedB y = markedA x) :
    Separated markedB (xs.filterMap f) (yes.filterMap f) (no.filterMap f) := by
  induction h with
  | nil => exact .nil
  | @take x _ _ _ hx _ ih =>
    cases fx : f x with
    | none => simpa [fx] using ih
    | some y => simpa [fx] using Separated.take ((marks x y fx).trans hx) ih
  | @skip x _ _ _ hx _ ih =>
    cases fx : f x with
    | none => simpa [fx] using ih
    | some y => simpa [fx] using Separated.skip ((marks x y fx).trans hx) ih

/-- The first guard stays first under a projection that retains guards
    and preserves the classification of each surviving action. -/
theorem GuardOrder.filterMap (h : GuardOrder guardA markedA xs ys) (f : α → Option β)
    (guards : ∀ x y, f x = some y → guardB y = guardA x)
    (marks : ∀ x y, f x = some y → markedB y = markedA x)
    (keep : ∀ x, guardA x = true → (f x).isSome = true) :
    GuardOrder guardB markedB (xs.filterMap f) (ys.filterMap f) := by
  have clearMap {zs : List α} (clear : ∀ x ∈ zs, guardA x = false) :
      ∀ y ∈ zs.filterMap f, guardB y = false := by
    intro y hy
    obtain ⟨x, hx, fx⟩ := List.mem_filterMap.mp hy
    exact (guards x y fx).trans (clear x hx)
  cases h with
  | noGuard clear => exact .noGuard (clearMap clear)
  | @split before moved ordinary rest g clear stop sep =>
    obtain ⟨y, fy⟩ := Option.isSome_iff_exists.mp (keep g stop)
    simp only [List.filterMap_append, List.filterMap_cons, fy]
    exact .split (clearMap clear) ((guards g y fy).trans stop) (sep.filterMap f marks)

/-- The order of destructor entries can be obtained by projecting the
    reordered owner list, even when some owners have no destructor. -/
theorem orderGuard_filterMap (f : α → Option β) (xs : List α)
    (guards : ∀ x y, f x = some y → guardB y = guardA x)
    (marks : ∀ x y, f x = some y → markedB y = markedA x)
    (keep : ∀ x, guardA x = true → (f x).isSome = true) :
    (orderGuard guardA markedA xs).filterMap f = orderGuard guardB markedB (xs.filterMap f) :=
  (guardOrder_iff.mp ((guardOrder_iff.mpr rfl).filterMap f guards marks keep)).symm

end Theseus
