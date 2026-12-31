import Theseus.Terminal.QueryExamples

/-! Selecting a position, a value, a count, a flag or a run length from
    a slice. Domain exclusions are answers in their own right. -/
namespace Theseus.Terminal.Query.Slice

private def remaining (target : Operation) (xs : List Int) (options : List Operation) :=
  options.filter fun op => op.answer xs 0 == target.answer xs 0

/-- Replay the actual selector on the answer path of every intended
    operation. At each step, check the length and strict progress. -/
def selects (target : Operation) : Nat → List Operation → Bool
  | 0, options => options.length == 1
  | n+1, options =>
    if options.length == 1 then true else
    let xs := neighborQuestion options
    let next := remaining target xs options
    xs.length ≤ 3 && next.length < options.length && selects target n next

#guard sliceModes.length == 42 && sliceModes.all fun op => selects op 4 sliceModes

theorem selects_target (target : Operation) (member : target ∈ sliceModes) :
    selects target 4 sliceModes := by
  have all : sliceModes.all fun op => selects op 4 sliceModes := by rfl
  exact List.all_eq_true.mp all target member

private def signature (op : Operation) :=
  [[0,0,0], [0,1,2], [2,1,0]].map fun xs => op.answer xs 0

def bucket (target : Operation) (options : List Operation) :=
  options.filter fun op => signature op == signature target

/-- Each uniform probe with differing predictions can be used only
    once. Once all three predictions are fixed, a single question
    suffices for every remaining ambiguity. -/
private def checkBuckets (options : List Operation) : Bool :=
  options.all fun target =>
    let candidates := bucket target options
    candidates.length ≤ 2 && selects target 1 candidates

#guard (sliceModes.map signature).eraseDups.length == 25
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
#guard (sliceModes.map fun op => sliceInputs.map (fun xs => op.answer xs 0)).eraseDups.length == 42

end Theseus.Terminal.Query.Slice
