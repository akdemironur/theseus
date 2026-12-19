import Theseus.Syntax

/-! First match is relative to the borrowed subrange. The C++ routines
add its start position and therefore return an absolute array index. -/
namespace Theseus.Library.Search

section FirstMatch
variable {α : Type} [DecidableEq α] {key : α} {xs : List α} {i j : Nat}

def seek (key : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = key then 0 else seek key xs + 1

structure First (key : α) (xs : List α) (i : Nat) : Prop where
  bound : i ≤ xs.length
  hit : i < xs.length → xs[i]? = some key
  earlier : ∀ j, j < i → xs[j]? ≠ some key

omit [DecidableEq α] in
theorem First.unique (hi : First key xs i) (hj : First key xs j) : i = j := by
  have a := hi.bound
  have b := hj.bound
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact (hj.earlier i lt (hi.hit (by omega))).elim
  · exact eq
  · exact (hi.earlier j gt (hj.hit (by omega))).elim

omit [DecidableEq α] in
theorem First.miss (h : First key xs i) : i = xs.length ↔ key ∉ xs := by
  constructor
  · rintro rfl member
    obtain ⟨j,hj,x⟩ := List.mem_iff_getElem.mp member
    exact h.earlier j hj (by simp [hj,x])
  · intro absent
    have := h.bound
    rcases Nat.eq_or_lt_of_le h.bound with eq|lt
    · exact eq
    exact (absent (List.mem_of_getElem? (h.hit lt))).elim

theorem seek_first (key : α) (xs : List α) : First key xs (seek key xs) := by
  induction xs with
  | nil => exact ⟨Nat.le_refl _,by simp [seek],by simp [seek]⟩
  | cons y ys ih =>
    rw [seek]
    split
    · subst y
      exact ⟨Nat.zero_le _,fun _ => rfl,by simp⟩
    · rename_i ne
      refine ⟨Nat.succ_le_succ ih.bound,?_,?_⟩
      · intro h
        exact ih.hit (Nat.lt_of_succ_lt_succ h)
      · intro j lt
        cases j with
        | zero => simpa using ne
        | succ j => exact ih.earlier j (Nat.lt_of_succ_lt_succ lt)

theorem seek_empty (key : α) : seek key [] = 0 := rfl

theorem seek_repeat (key : α) (xs : List α) :
    seek key (key :: key :: xs) = 0 := by simp [seek]

theorem seek_miss (key : α) (xs : List α) : seek key xs = xs.length ↔ key ∉ xs :=
  (seek_first key xs).miss

theorem first_subrange (left xs right : List α) (key : α) :
    let i := left.length + seek key xs
    i ≤ left.length + xs.length ∧
    (i < left.length + xs.length → (left ++ xs ++ right)[i]? = some key) ∧
    ∀ j, left.length ≤ j → j < i → (left ++ xs ++ right)[j]? ≠ some key := by
  have spec := seek_first key xs
  have := spec.bound
  dsimp
  refine ⟨by omega,?_,?_⟩
  · intro lt
    rw [List.getElem?_append_left (by simp; omega),
      List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]
    exact spec.hit (by omega)
  · intro j lo hi
    rw [List.getElem?_append_left (by simp; omega),List.getElem?_append_right lo]
    exact spec.earlier _ (by omega)

omit [DecidableEq α] in
theorem reject_later_duplicate (key : α) (xs : List α) (positive : 0 < i) :
    ¬First key (key :: key :: xs) i :=
  fun h => h.earlier 0 positive rfl

omit [DecidableEq α] in
theorem reject_false_hit (key : α) (xs : List α) (absent : key ∉ xs)
    (inside : i < xs.length) : ¬First key xs i :=
  fun h => Nat.ne_of_lt inside (h.miss.mpr absent)

end FirstMatch

/-- These are the two scalar representations selected by the example.
The iterator and search proofs do not enumerate capacities. -/
inductive Scalar where
  | signed
  | unsigned
  deriving DecidableEq, Repr

def Scalar.ty : Scalar → Ty
  | .signed => .int
  | .unsigned => .uint

def Scalar.fits : Scalar → Int → Prop
  | .signed, x => -2147483648 ≤ x ∧ x ≤ 2147483647
  | .unsigned, x => 0 ≤ x ∧ x ≤ 4294967295

inductive Mode where
  | raw
  | object
  deriving DecidableEq, Repr

end Theseus.Library.Search
