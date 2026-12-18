/-! Finite evaluation orders. Inserting at each cut preserves multiplicity
    without comparing elements. The call rules use indexed expressions, so
    two occurrences of the same expression still have distinct positions. -/

namespace Theseus

variable {α : Type u} {xs ys : List α}

private def insertions (x : α) : List α → List (List α)
  | [] => [[x]]
  | y :: rest => (x :: y :: rest) :: (insertions x rest).map (y :: ·)

private theorem insertion_perm {x : α} (h : ys ∈ insertions x xs) :
    ys.Perm (x :: xs) := by
  induction xs generalizing ys with
  | nil =>
    obtain rfl := List.mem_singleton.mp h
    exact .refl _
  | cons y rest ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact .refl _
    obtain ⟨zs, hz, rfl⟩ := List.mem_map.mp hm
    exact ((ih hz).cons y).trans (.swap _ _ _)

private theorem insertion_at (x : α) (left right : List α) :
    left ++ x :: right ∈ insertions x (left ++ right) := by
  induction left with
  | nil => cases right <;> simp [insertions]
  | cons y rest ih =>
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_, ih, rfl⟩))

/-- Enumerate every permutation, visiting the original list first. -/
def permutations : List α → List (List α)
  | [] => [[]]
  | x :: rest => (permutations rest).flatMap (insertions x)

@[simp] theorem mem_permutations_iff : ys ∈ permutations xs ↔ ys.Perm xs := by
  induction xs generalizing ys with
  | nil => simp [permutations]
  | cons x rest ih =>
    rw [permutations, List.mem_flatMap]
    constructor
    · rintro ⟨zs, hz, h⟩
      exact (insertion_perm h).trans ((ih.mp hz).cons x)
    · intro h
      have hx := h.mem_iff.mpr (List.mem_cons_self (a := x) (l := rest))
      obtain ⟨left, right, rfl⟩ := List.mem_iff_append.mp hx
      exact ⟨left ++ right, ih.mpr (List.perm_middle.symm.trans h).cons_inv,
        insertion_at x left right⟩

/-- A method evaluates the receiver first. A free call permutes all arguments. -/
def orders (pin : Bool) (xs : List α) : List (List α) :=
  match pin with
  | false => permutations xs
  | true =>
    match xs with
    | [] => [[]]
    | x :: rest => (permutations rest).map (x :: ·)

@[simp] theorem mem_orders_iff {pin : Bool} :
    ys ∈ orders pin xs ↔ ys.Perm xs ∧ (pin = true → ys.head? = xs.head?) := by
  cases pin with
  | false => simp [orders]
  | true =>
    cases xs with
    | nil => cases ys <;> simp [orders]
    | cons x rest =>
      rw [orders, List.mem_map]
      constructor
      · rintro ⟨zs, h, rfl⟩
        exact ⟨(mem_permutations_iff.mp h).cons x, fun _ => rfl⟩
      · rintro ⟨h, head⟩
        cases ys with
        | nil => exact (List.not_perm_nil_cons x rest h).elim
        | cons y tail =>
          have : y = x := Option.some.inj (head rfl)
          subst y
          exact ⟨tail, mem_permutations_iff.mpr h.cons_inv, rfl⟩

/-- The first schedule is already covered by the fixed transition. -/
theorem permutations_eq_cons (xs : List α) :
    permutations xs = xs :: (permutations xs).tail := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [permutations, ih]
    cases rest <;> rfl

theorem orders_eq_cons (pin : Bool) (xs : List α) :
    orders pin xs = xs :: (orders pin xs).tail := by
  cases pin with
  | false => exact permutations_eq_cons xs
  | true =>
    cases xs with
    | nil => rfl
    | cons x rest =>
      rw [orders, permutations_eq_cons rest]
      rfl

end Theseus
