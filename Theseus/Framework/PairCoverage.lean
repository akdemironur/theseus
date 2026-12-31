import Theseus.Framework.TransformMap

/-! Coverage for detectors that emit one bit per adjacent pair and a
    trailing zero. The same comparison outcomes may occur in several
    inputs. No pair spans the boundary between inputs. -/
namespace Theseus.Framework.Buffer.Mutable.PairCoverage

/-- Compare the left element to its right neighbor. A rise is `.lt`. -/
def observed (xs : List Int) : List Ordering :=
  xs.zipWith compare xs.tail

def missing (inputs : List (List Int)) : List Ordering :=
  [.lt, .eq, .gt].filter fun o => !(inputs.flatMap observed).contains o

def flags (f : Ordering → Bool) (xs : List Int) : List Int :=
  (observed xs).map (fun o => if f o then 1 else 0) ++
    if xs.isEmpty then [] else [0]

theorem observed_length (xs : List Int) : (observed xs).length = xs.length - 1 := by
  simp [observed, Nat.min_eq_right (Nat.sub_le _ _)]

theorem mem_missing {inputs : List (List Int)} {o : Ordering} :
    o ∈ missing inputs ↔ o ∉ inputs.flatMap observed := by
  have all : o ∈ [Ordering.lt, .eq, .gt] := by cases o <;> decide
  simp only [missing, List.mem_filter, all, true_and, List.contains_eq_mem]
  simp

theorem complete_iff (inputs : List (List Int)) :
    missing inputs = [] ↔ ∀ o, o ∈ inputs.flatMap observed := by
  simp [List.eq_nil_iff_forall_not_mem, mem_missing]

theorem flags_eq_iff (xs : List Int) (f g : Ordering → Bool) :
    flags f xs = flags g xs ↔ ∀ o ∈ observed xs, f o = g o := by
  unfold flags
  rw [List.append_left_inj, List.map_inj_left]
  apply forall_congr'
  intro o
  cases f o <;> cases g o <;> simp

/-- Exactly when every order is present, the output examples determine
    an arbitrary Boolean predicate of the comparison. -/
theorem identifies_iff (inputs : List (List Int)) :
    missing inputs = [] ↔ ∀ f g : Ordering → Bool,
      (∀ xs ∈ inputs, flags f xs = flags g xs) → f = g := by
  rw [complete_iff]
  constructor
  · intro all f g agree
    funext o
    obtain ⟨xs, hx, ho⟩ := List.mem_flatMap.mp (all o)
    exact (flags_eq_iff xs f g).mp (agree xs hx) o ho
  · intro unique o
    apply Decidable.byContradiction
    intro absent
    have h := unique (fun _ => false) (fun t => t == o) (by
      intro xs hx
      refine (flags_eq_iff _ _ _).mpr ?_
      intro t ht
      have ne : t ≠ o := by
        rintro rfl
        exact absent (List.mem_flatMap.mpr ⟨xs, hx, ht⟩)
      simp [ne])
    simpa using congrFun h o

theorem minimum_pairs {inputs : List (List Int)} (ok : missing inputs = []) :
    3 ≤ (inputs.flatMap observed).length := by
  have distinct : [Ordering.lt, .eq, .gt].Nodup := by decide
  exact distinct.length_le_of_subset fun {o} _ => (complete_iff inputs).mp ok o

theorem single_minimal {xs : List Int} (ok : missing [xs] = []) :
    4 ≤ xs.length := by
  have h := minimum_pairs ok
  simp [observed_length] at h
  omega

def completeProbe : List Int := [0, 2, 1, 1]

theorem probe_complete : missing [completeProbe] = [] := by decide

theorem flags_length (f : Ordering → Bool) (xs : List Int) :
    (flags f xs).length = xs.length := by
  cases xs <;> simp [flags, observed_length]

private theorem flags_as_range (f : Ordering → Bool) (xs : List Int) :
    flags f xs = (List.range xs.length).map (fun j =>
      if j + 1 < xs.length then
        if f (compare (cell xs j) (cell xs (j + 1))) then (1 : Int) else 0
      else 0) := by
  apply List.ext_getElem (by simp [flags_length])
  intro j hj _
  rw [List.getElem_map, List.getElem_range]
  rw [flags_length] at hj
  by_cases next : j + 1 < xs.length
  · rw [ite_eq_left next]
    have inside : j < ((observed xs).map (fun o => if f o then (1 : Int) else 0)).length := by
      rw [List.length_map, observed_length]
      omega
    unfold flags
    erw [List.getElem_append_left inside, List.getElem_map]
    simp [observed, List.getElem_zipWith, List.getElem_tail, cell,
      List.getElem?_eq_getElem hj, List.getElem?_eq_getElem next]
  · rw [ite_eq_right next]
    have last : ((observed xs).map (fun o => if f o then (1 : Int) else 0)).length = j := by
      rw [List.length_map, observed_length]
      omega
    have nonempty : xs.isEmpty = false := by
      cases xs <;> simp_all
    unfold flags
    erw [List.getElem_append_right (Nat.le_of_eq last)]
    simp [last, nonempty]

theorem flags_rise (xs : List Int) : flags (· == .lt) xs = MapOp.markRise.output xs := by
  rw [flags_as_range]
  unfold MapOp.output
  simp only [beq_iff_eq, Int.compare_eq_lt]
  rfl

theorem flags_fall (xs : List Int) : flags (· == .gt) xs = MapOp.markFall.output xs := by
  rw [flags_as_range]
  unfold MapOp.output
  simp only [beq_iff_eq, Int.compare_eq_gt]
  rfl

theorem flags_change (xs : List Int) : flags (· != .eq) xs = MapOp.markChange.output xs := by
  rw [flags_as_range]
  unfold MapOp.output
  simp only [bne_iff_ne, ne_eq, Int.compare_eq_eq]
  rfl

theorem flags_equal (xs : List Int) : flags (· == .eq) xs = MapOp.markEqual.output xs := by
  rw [flags_as_range]
  unfold MapOp.output
  simp only [beq_iff_eq, Int.compare_eq_eq]
  rfl

/-- Counting marked cells recovers the objective of a read-only
    adjacent-pair query. The final zero contributes nothing. -/
theorem count_flags (f : Ordering → Bool) (xs : List Int) :
    (flags f xs).count 1 =
      (xs.zip xs.tail).countP (fun p => f (compare p.1 p.2)) := by
  have h : (if xs.isEmpty then [] else [0] : List Int).count 1 = 0 := by
    split <;> decide
  rw [flags, List.count_append, h, Nat.add_zero, observed, ← List.map_uncurry_zip_eq_zipWith,
    List.count_eq_countP, List.countP_map, List.countP_map]
  apply List.countP_congr
  intro p _
  simp only [Function.comp_apply, Function.uncurry]
  cases f (compare p.1 p.2) <;> decide

theorem count_rises (xs : List Int) :
    (MapOp.markRise.output xs).count 1 = (xs.zip xs.tail).countP (fun p => decide (p.2 > p.1)) := by
  rw [← flags_rise, count_flags]
  apply List.countP_congr
  intros
  simp [Int.compare_eq_lt, gt_iff_lt]

theorem count_falls (xs : List Int) :
    (MapOp.markFall.output xs).count 1 = (xs.zip xs.tail).countP (fun p => decide (p.2 < p.1)) := by
  rw [← flags_fall, count_flags]
  apply List.countP_congr
  intros
  simp [Int.compare_eq_gt]

theorem count_changes (xs : List Int) :
    (MapOp.markChange.output xs).count 1 = (xs.zip xs.tail).countP (fun p => decide (p.2 ≠ p.1)) := by
  rw [← flags_change, count_flags]
  apply List.countP_congr
  intros
  simp [ne_comm]

theorem count_repeats (xs : List Int) :
    (MapOp.markEqual.output xs).count 1 = (xs.zip xs.tail).countP (fun p => decide (p.2 = p.1)) := by
  rw [← flags_equal, count_flags]
  apply List.countP_congr
  intro p _
  simpa only [beq_iff_eq, Int.compare_eq_eq, decide_eq_true_eq] using
    (eq_comm (a := p.1) (b := p.2))

end Theseus.Framework.Buffer.Mutable.PairCoverage
