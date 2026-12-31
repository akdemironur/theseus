import Theseus.Terminal.QueryExamples

/-! A lower bound for asking the short slice questions in a single batch. -/
namespace Theseus.Terminal.Query.Slice

/-- With at most three elements, a count differs from its existential
    flag only on two hits. The longest run differs from the prefix only
    on a miss followed by a hit. Each group covers rises, falls and ties. -/
private def required : List (Operation × Operation) :=
  [(.pairCount .gt, .order .lt false), (.pairCount .lt, .order .gt false),
   (.pairCount .eq, .order .eq false), (.pairRun .gt, .adjacent .ge true),
   (.pairRun .lt, .adjacent .le true), (.pairRun .eq, .adjacent .ne true)]

private def hits (xs : List Int) :=
  required.filter fun p => p.1.answer xs 0 != p.2.answer xs 0

private theorem included (p : Operation × Operation) (mem : p ∈ required) :
    p.1 ∈ sliceModes ∧ p.2 ∈ sliceModes ∧ p.1 ≠ p.2 := by
  simp [required] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [sliceModes, neighborModes, orderModes, adjacentModes, pairCountModes,
      pairRunModes, pairModes]

private def agrees (a b c d : Int) :=
  ∀ op, CountWhere.matches [⟨op,.key⟩] a b = CountWhere.matches [⟨op,.key⟩] c d

private theorem agree_of_order (a b c d : Int) (less : a < b ↔ c < d) (more : b < a ↔ d < c) :
    agrees a b c d := by
  intro op
  simp only [CountWhere.matches, List.all_cons, List.all_nil, Bool.and_true]
  apply Bool.eq_iff_iff.mpr
  cases op
  · change (a == b) = true ↔ (c == d) = true
    simp only [beq_iff_eq]
    omega
  · change (a != b) = true ↔ (c != d) = true
    simp only [bne_iff_ne]
    omega
  · change decide (a < b) = true ↔ decide (c < d) = true
    simp only [decide_eq_true_eq, less]
  · change decide (a ≤ b) = true ↔ decide (c ≤ d) = true
    simp only [decide_eq_true_eq]
    omega
  · change decide (b < a) = true ↔ decide (d < c) = true
    simp only [decide_eq_true_eq, more]
  · change decide (b ≤ a) = true ↔ decide (d ≤ c) = true
    simp only [decide_eq_true_eq]
    omega

/-- Each neighboring comparison can be recentered at zero independently.
    The outside values are never compared to each other. -/
private theorem normalize (a b : Int) :
    ∃ x ∈ [-1,0,1], agrees a b x 0 ∧ agrees b a 0 x := by
  rcases Int.lt_trichotomy a b with lt | eq | gt
  · exact ⟨-1, by simp, agree_of_order _ _ _ _ (by omega) (by omega),
      agree_of_order _ _ _ _ (by omega) (by omega)⟩
  · exact ⟨0, by simp, agree_of_order _ _ _ _ (by omega) (by omega),
      agree_of_order _ _ _ _ (by omega) (by omega)⟩
  · exact ⟨1, by simp, agree_of_order _ _ _ _ (by omega) (by omega),
      agree_of_order _ _ _ _ (by omega) (by omega)⟩

private def row (a b c : Int) (triple : Bool) := if triple then [a,b,c] else [a,b]

private theorem congruent (a b c x y : Int) (triple : Bool)
    (h₁ : agrees a b x 0) (h₂ : agrees b a 0 x)
    (h₃ : agrees b c 0 y) (h₄ : agrees c b y 0) :
    hits (row a b c triple) = hits (row x 0 y triple) := by
  unfold agrees at *
  simp only [CountWhere.matches, List.all_cons, List.all_nil, Bool.and_true] at h₁ h₂ h₃ h₄
  apply List.filter_congr
  intro p mem
  simp [required] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl <;> cases triple <;>
    simp [row, Operation.answer, CountWhere.pairCount, CountWhere.orderFlag, CountWhere.pairRun,
      CountWhere.adjacent, List.range_succ, List.findIdx_cons, CountWhere.matches,
      List.countP_cons, h₁, h₂, h₃, h₄]

private theorem row_bound (a b c : Int) (triple : Bool) : (hits (row a b c triple)).length ≤ 1 := by
  obtain ⟨x, hx, h₁, h₂⟩ := normalize a b
  obtain ⟨y, hy, h₄, h₃⟩ := normalize c b
  rw [congruent a b c x y triple h₁ h₂ h₃ h₄]
  simp at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> cases triple <;> decide

private theorem bound (xs : List Int) (short : xs.length ≤ 3) : (hits xs).length ≤ 1 := by
  match xs with
  | [] => decide
  | [_] => exact Nat.zero_le _
  | [a,b] => exact row_bound a b 0 false
  | [a,b,c] => exact row_bound a b c true
  | _ :: _ :: _ :: _ :: _ => simp at short

/-- All contracts give distinct vectors of results over the batch. -/
def batchSeparates (inputs : List (List Int)) : Prop :=
  (sliceModes.map fun op => inputs.map (fun xs => op.answer xs 0)).Nodup

private theorem witness (inputs : List (List Int)) (ops : List Operation)
    (distinct : (ops.map fun op => inputs.map (fun xs => op.answer xs 0)).Nodup)
    (a b : Operation) (ha : a ∈ ops) (hb : b ∈ ops) (diff : a ≠ b) :
    ∃ xs ∈ inputs, a.answer xs 0 ≠ b.answer xs 0 := by
  apply Classical.byContradiction
  intro same
  have eq : inputs.map (fun xs => a.answer xs 0) = inputs.map (fun xs => b.answer xs 0) := by
    apply List.map_congr_left
    intro xs hx
    exact Classical.byContradiction (fun h => same ⟨xs, hx, h⟩)
  induction ops with
  | nil => simp at ha
  | cons op ops ih =>
    rw [List.map_cons, List.nodup_cons] at distinct
    rcases List.mem_cons.mp ha with rfl | left <;> rcases List.mem_cons.mp hb with rfl | right
    · exact diff rfl
    · exact distinct.1 (List.mem_map.mpr ⟨_, right, eq.symm⟩)
    · exact distinct.1 (List.mem_map.mpr ⟨_, left, eq⟩)
    · exact ih distinct.2 left right

theorem batch_sufficient : sliceInputs.length = 6 ∧
    (∀ xs ∈ sliceInputs, xs.length ≤ 3) ∧ batchSeparates sliceInputs := by
  refine ⟨rfl, by simp [sliceInputs, sliceUniform], ?_⟩
  unfold batchSeparates
  decide +kernel

/-- Any fixed set of inputs of length at most three which distinguishes
    all slice contracts has at least six members. -/
theorem batch_minimal (inputs : List (List Int)) (short : ∀ xs ∈ inputs, xs.length ≤ 3)
    (separates : batchSeparates inputs) : 6 ≤ inputs.length := by
  have subset : required ⊆ inputs.flatMap hits := by
    intro p mem
    obtain ⟨left, right, diff⟩ := included p mem
    obtain ⟨xs, hx, distinguishes⟩ := witness inputs _ separates _ _ left right diff
    exact List.mem_flatMap.mpr ⟨xs, hx, List.mem_filter.mpr ⟨mem, bne_iff_ne.mpr distinguishes⟩⟩
  have distinct : required.Nodup := by simp [required]
  refine Nat.le_trans (distinct.length_le_of_subset subset) ?_
  clear subset separates
  induction inputs with
  | nil => simp
  | cons xs inputs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have head := bound xs (short xs (by simp))
    have tail := ih (fun x hx => short x (by simp [hx]))
    omega

end Theseus.Terminal.Query.Slice
