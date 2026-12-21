import PolicyInput

namespace Count.Replay.PolicyOnly
open Theseus Theseus.Framework Theseus.Framework.Revalidate

/-- A different priority on a nonmatching registration does not change
    either answer. A different priority on the comparison changes that
    candidate's payload while preserving the law and the progress choice. -/
theorem distinguish (a : Args) :
    stable (raiseAt 0) ∧ stable (raiseAt 1) ∧
    plan.resolve (now a (raiseAt 0)) = (prior a).answer ∧
    (plan.resolve (now a (raiseAt 1))).2.2 =
      (some {comparison with priority := comparison.priority + 1},some increment) ∧
    plan.resolve (now a (raiseAt 1)) ≠ (prior a).answer := by
  refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,?_⟩
  intro eq
  have bad : comparison.priority + 1 = comparison.priority := congrArg (fun x : plan.Answer =>
    (x.2.2.1.map Candidate.priority).getD 0) eq
  exact Nat.succ_ne_self _ bad

#print axioms distinguish
end Count.Replay.PolicyOnly
