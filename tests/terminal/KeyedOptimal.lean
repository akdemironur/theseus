import Theseus.Terminal.QueryExamples

/-! Lower bounds for an interview about a slice and an integer parameter. -/
namespace Theseus.Terminal.Query.KeyedOptimal

private def counters : List Operation :=
  ([.equal, .ne, .lt, .le, .gt, .ge] : List Kind).map Operation.named ++ transitionModes

private theorem counters_sublist : counters.Sublist keyedModes := by
  unfold counters keyedModes
  apply List.Sublist.append _ (List.Sublist.refl _)
  apply List.Sublist.trans _ (List.sublist_append_left _ _)
  apply List.Sublist.map
  exact List.sublist_append_left [Kind.equal, .ne, .lt, .le, .gt, .ge] [.lower, .upper]

private theorem bounded (op : Operation) (h : op ∈ counters) (xs : List Int) (key : Int) :
    ∃ i ≤ xs.length, op.answer xs key = some (Int.ofNat i) := by
  have transition (o : CountWhere.Op) :
      CountWhere.transitions o xs key ≤ xs.length := by
    unfold CountWhere.transitions
    exact Nat.le_trans List.countP_le_length (by simp)
  simp [counters, transitionModes] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨_, transition _, rfl⟩
    | exact ⟨_, List.countP_le_length, rfl⟩
    | exact ⟨_, List.count_le_length, rfl⟩

private theorem matches_key (op : CountWhere.Op) (x y : Int) :
    CountWhere.matches [⟨op, .key⟩] x y =
      match op with
      | .eq => decide (x = y)
      | .ne => decide (x ≠ y)
      | .lt => decide (x < y)
      | .le => decide (x ≤ y)
      | .gt => decide (x > y)
      | .ge => decide (x ≥ y) := by
  simp only [CountWhere.matches, List.all_cons, List.all_nil, Bool.and_true]
  cases op with
  | eq => change (x == y) = decide (x = y); apply Bool.eq_iff_iff.mpr; simp
  | ne => change (x != y) = decide (x ≠ y); apply Bool.eq_iff_iff.mpr; simp
  | _ => rfl

private def witnesses : Operation → Operation × Operation
  | .named .ne | .named .lt => (.named .equal, .named .le)
  | .named .gt => (.named .equal, .named .ge)
  | .transition .gt => (.transition .eq, .transition .ge)
  | .transition .lt | .transition .ne => (.transition .eq, .transition .le)
  | .transition _ => (.transition .lt, .transition .le)
  | _ => (.named .lt, .named .le)

/-- Missing a comparison category makes two other counts coincide.
    The colliding pair depends only on the absent category. -/
private theorem collision (op : Operation) (member : op ∈ counters) :
    ∃ p q, [p,q].Sublist counters ∧ ∀ xs key, op.answer xs key = some 0 →
      p.answer xs key = q.answer xs key := by
  refine ⟨(witnesses op).1, (witnesses op).2, ?_⟩
  simp [counters, transitionModes] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [witnesses]
    constructor
    · repeat' first | apply List.nil_sublist | apply List.Sublist.cons_cons | apply List.Sublist.cons
    · intro xs key h
      simp +decide [Operation.answer, predict, CountWhere.transitions, Int.ofNat_inj,
        List.count_eq_countP, matches_key] at h ⊢
      apply List.countP_congr
      intro z hz
      first | specialize h z hz | specialize h z.1 z.2 hz
      simp at h ⊢
      omega

/-- The twelve counters require twelve distinct answer pairs, none of
    which can be zero in both coordinates. -/
theorem capacity (xs ys : List Int) (a b : Int)
    (distinct : (keyedModes.map fun op => (op.answer xs a, op.answer ys b)).Nodup) :
    13 ≤ (xs.length + 1) * (ys.length + 1) := by
  let answers := fun op : Operation => (op.answer xs a, op.answer ys b)
  let grid := (List.range (xs.length + 1)).flatMap fun i =>
    (List.range (ys.length + 1)).map fun j => (some (Int.ofNat i), some (Int.ofNat j))
  have sub : counters.map answers ⊆ grid := by
    intro p h
    obtain ⟨op, member, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, hi, ei⟩ := bounded op member xs a
    obtain ⟨j, hj, ej⟩ := bounded op member ys b
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), by simp [answers, ei, ej]⟩⟩
  have separate := distinct.sublist (counters_sublist.map answers)
  have absent : (some 0, some 0) ∉ counters.map answers := by
    intro present
    obtain ⟨op, member, zero⟩ := List.mem_map.mp present
    obtain ⟨p, q, pair, collide⟩ := collision op member
    obtain ⟨left, right⟩ := Prod.mk.inj zero
    have same : answers p = answers q := Prod.ext (collide xs a left) (collide ys b right)
    have different := separate.sublist (pair.map answers)
    simp [same] at different
  have origin : (some 0, some 0) ∈ grid := by simp [grid]
  have count := (List.nodup_cons.mpr ⟨absent, separate⟩).length_le_of_subset
    (List.cons_subset.mpr ⟨origin, sub⟩)
  rw [List.length_cons, List.length_map, show counters.length = 12 by rfl] at count
  simp [grid, List.length_flatMap] at count
  change 13 ≤ ((List.range (xs.length + 1)).map (Function.const Nat (ys.length + 1))).sum at count
  simpa [List.map_const, List.sum_replicate_nat] using count

theorem six_entries (xs ys : List Int) (a b : Int)
    (distinct : (keyedModes.map fun op => (op.answer xs a, op.answer ys b)).Nodup) :
    6 ≤ xs.length + ys.length := by
  have bound := capacity xs ys a b distinct
  by_cases short : xs.length + ys.length < 6
  · have cases : xs.length = 0 ∨ xs.length = 1 ∨ xs.length = 2 ∨
        xs.length = 3 ∨ xs.length = 4 ∨ xs.length = 5 := by omega
    rcases cases with h | h | h | h | h | h <;> rw [h] at bound <;> omega
  omega

theorem needs_triple (xs ys : List Int) (a b : Int)
    (distinct : (keyedModes.map fun op => (op.answer xs a, op.answer ys b)).Nodup) :
    3 ≤ max xs.length ys.length := by
  have := six_entries xs ys a b distinct
  omega

end Theseus.Terminal.Query.KeyedOptimal
