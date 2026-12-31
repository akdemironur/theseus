import Theseus.Terminal.QueryExamples

/-! Selecting a position, a value, a count, a flag, a run length or a
    subarray sum. Domain exclusions are answers in their own right. -/
namespace Theseus.Terminal.Query.Slice

/-- The interview checks every raw addition, including the sums on
    which the next iteration may choose to restart. -/
theorem subarray_answer_iff (kind : Extremum) (nonempty : Bool) (xs : List Int) (z : Int) :
    let pick : Int → Int → Int := match kind with
      | .minimum => min
      | .maximum => max
    let values := xs.scanl (fun acc x => pick 0 acc + x) 0
    (Operation.subarray kind nonempty).answer xs 0 = some z ↔
      (xs.length ≤ 2147483647 ∧ (nonempty → 0 < xs.length) ∧
        (∀ x ∈ xs, -2147483648 ≤ x ∧ x ≤ 2147483647) ∧
        ∀ y ∈ values, -2147483648 ≤ y ∧ y ≤ 2147483647) ∧
      z = values.tail.foldl pick (if nonempty then xs.headD 0 else 0) := by
  intro pick values
  have check (b : Bool) (r : Option Int) :
      (do guard b; r) = some z ↔ b ∧ r = some z := by
    cases b <;> simp [guard, Option.bind]
  unfold Operation.answer Extremum.subarray?
  dsimp only
  rw [check, check]
  cases kind <;> cases nonempty <;> simp [values, pick, List.length_pos_iff, eq_comm (b := z),
    and_assoc, and_left_comm, and_comm]

theorem subarray_two_suffice :
    subarrayModes.length = 4 ∧ subarrayInputs.length = 2 ∧
    (∀ xs ∈ subarrayInputs, xs.length ≤ 2) ∧
    (subarrayModes.map fun op => subarrayInputs.map (fun xs => op.answer xs 0)).Nodup := by
  refine ⟨rfl, rfl, by simp [subarrayInputs], ?_⟩
  decide +kernel

/-- Empty input excludes both nonempty contracts. Otherwise the first
    element's sign makes one extremum independent of the empty policy.
    Overflow also excludes both policies for that direction. -/
theorem subarray_one_insufficient (xs : List Int) :
    ¬(subarrayModes.map fun op => op.answer xs 0).Nodup := by
  let f := fun k b => (Operation.subarray k b).answer xs 0
  suffices collision : f .minimum true = f .maximum true ∨
      f .minimum true = f .minimum false ∨ f .maximum true = f .maximum false by
    rcases collision with h | h | h <;> unfold f at h <;> simp [subarrayModes, h]
  unfold f
  match xs with
  | [] => left; rfl
  | x :: xs =>
    right
    by_cases neg : x ≤ 0
    · left
      cases xs <;> simp [Operation.answer, Extremum.subarray?,
        List.scanl_cons, Int.min_eq_right neg]
    · right
      cases xs <;> simp [Operation.answer, Extremum.subarray?,
        List.scanl_cons, Int.max_eq_right (by omega : 0 ≤ x)]

/-- No number of singleton or empty examples can distinguish the
    two extrema when an element is required. -/
theorem subarray_pair_needed (inputs : List (List Int))
    (distinct : (subarrayModes.map fun op => inputs.map (fun xs => op.answer xs 0)).Nodup) :
    ∃ xs ∈ inputs, 2 ≤ xs.length := by
  apply Classical.byContradiction
  intro short
  have same : inputs.map (fun xs => (Operation.subarray .minimum true).answer xs 0) =
      inputs.map (fun xs => (Operation.subarray .maximum true).answer xs 0) := by
    apply List.map_congr_left
    intro xs mem
    match xs with
    | [] => rfl
    | [_] => simp [Operation.answer, Extremum.subarray?]
    | _ :: _ :: _ => exact absurd ⟨_, mem, by simp⟩ short
  simp [subarrayModes, same] at distinct

private def remaining (target : Operation) (xs : List Int) (options : List Operation) :=
  options.filter fun op => op.answer xs 0 == target.answer xs 0

/-- Replay the actual selector on the answer path of every intended
    operation. At each step, check the length and strict progress. -/
def selects (target : Operation) : Nat → List Operation → Bool
  | 0, options => options.length == 1
  | n+1, options =>
    if options.length == 1 then true else
    let xs := sliceQuestion options
    let next := remaining target xs options
    xs.length ≤ 3 && next.length < options.length && selects target n next

#guard sliceModes.length == 46 && sliceModes.all fun op => selects op 4 sliceModes

theorem selects_target (target : Operation) (member : target ∈ sliceModes) :
    selects target 4 sliceModes := by
  have all : sliceModes.all fun op => selects op 4 sliceModes := by rfl
  exact List.all_eq_true.mp all target member

/-- Even with all slice alternatives in play, subarray targets take just
    two questions. The answer to one triple pins the direction of the
    extremum and the opposite sign reveals the empty-subarray policy. -/
theorem selects_subarray (target : Operation) (member : target ∈ subarrayModes) :
    selects target 2 sliceModes := by
  have all : subarrayModes.all fun op => selects op 2 sliceModes := by rfl
  exact List.all_eq_true.mp all target member

private def signature (op : Operation) :=
  sliceUniform.map fun xs => op.answer xs 0

def bucket (target : Operation) (options : List Operation) :=
  options.filter fun op => signature op == signature target

/-- Each uniform probe with differing predictions can be used only
    once. Once all three predictions are fixed, a single question
    suffices for every remaining ambiguity. -/
private def checkBuckets (options : List Operation) : Bool :=
  options.all fun target =>
    let candidates := bucket target options
    candidates.length ≤ 2 && selects target 1 candidates

#guard (sliceModes.map signature).eraseDups.length == 30
private theorem checked : checkBuckets sliceModes := by rfl

/-- Examples supplied in advance only remove options. A nontrivial
    uniform bucket in a filtered list must be the entire original pair. -/
theorem resolves_subset (known : List Operation) (target : Operation)
    (prior : known.Sublist sliceModes) (member : target ∈ known) :
    selects target 1 (bucket target known) := by
  have cert := List.all_eq_true.mp checked target (prior.subset member)
  have ⟨bound, finalStep⟩ : (bucket target sliceModes).length ≤ 2 ∧
      selects target 1 (bucket target sliceModes) := by simpa using cert
  have sub : (bucket target known).Sublist (bucket target sliceModes) := prior.filter _
  have present : target ∈ bucket target known := by simp [bucket, member]
  have pos := List.length_pos_of_mem present
  by_cases one : (bucket target known).length = 1
  · simp [selects, one]
  · rw [sub.eq_of_length_le (by omega)]
    exact finalStep

-- Offline, three rotations of a single 1 suffice as additional examples.
#guard sliceInputs.length == 6 && sliceInputs.all fun xs => xs.length ≤ 3
#guard (sliceModes.map fun op => sliceInputs.map (fun xs => op.answer xs 0)).eraseDups.length == 46

end Theseus.Terminal.Query.Slice
