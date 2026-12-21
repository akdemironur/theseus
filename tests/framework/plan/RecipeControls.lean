import Theseus.Framework.Reconstruction

namespace RecipeControls
open Lean Meta Elab Tactic

/-- Catch the exception directly, with no test harness rollback. -/
elab "check_recipe_rollback " body:tacticSeq : tactic => do
  let original ← getGoals
  let g ← getMainGoal
  let target ← g.getType
  let tag ← g.getTag
  let failed ← try
    withoutRecover <| evalTactic body
    pure false
  catch ex =>
    if ex.isInterrupt then throw ex
    pure true
  unless failed do throwError "expected failed reconstruction"
  unless original == (← getGoals) && !(← g.isAssignedOrDelayedAssigned) &&
      target.equal (← g.getType) && tag == (← g.getTag) do
    throwError "goal changed after failed reconstruction"

/-- All unsuccessful attempts leave the original goal available. -/
theorem transaction {a b : Prop} (ha : a) (hb : b) : a ∧ b := by
  fail_if_success cpp_reconstruct against (a ∧ b)
  fail_if_success
    cpp_reconstruct against (a ∧ b)
    | [] 2 => constructor
    | [0] 0 => exact ha
  fail_if_success
    cpp_reconstruct against (a ∧ b)
    | [] 2 => constructor
    | [1] 0 => exact hb
    | [0] 0 => exact ha
  fail_if_success
    cpp_reconstruct against (b ∧ a)
    | [] 0 => exact ⟨ha,hb⟩
  check_recipe_rollback
    cpp_reconstruct against (a ∧ b)
    | [] 2 => constructor
    | [0] 0 => exact ha
    | [1] 0 => exact ha
  check_recipe_rollback
    cpp_reconstruct against (a ∧ b)
    | [] 1 => constructor
    | [0] by_hand
  fail_if_success
    cpp_reconstruct against (a ∧ b)
    | [] 2 => constructor
    | [0] by_hand
    | [1] 0 "stale" => exact hb
  fail_if_success
    cpp_reconstruct against (a ∧ b)
    | [] 0 => skip
  guard_target =ₛ a ∧ b
  cpp_reconstruct against (a ∧ b)
  | [] 2 => constructor
  | [0] "left" by_hand
  | [1] 0 "right" => exact hb
  guard_target =ₛ a
  exact ha

theorem adjacent {a b : Prop} (ha : a) (hb : b) : (a ∧ b) ∧ b := by
  constructor
  cpp_reconstruct against (a ∧ b)
  | [] 2 => constructor
  | [0] by_hand
  | [1] by_hand
  · exact ha
  · exact hb
  exact hb

theorem emptyOutline : True := by
  fail_if_success cpp_recipe?
  trivial

-- The deliberately wrong closing term is only inspected.
/-- info: [{"children":2,"manual":false,"path":[],"route":null},{"children":0,"manual":false,"path":[0],"route":null},{"children":0,"manual":true,"path":[1],"route":null}] -/
#guard_msgs in
theorem preview : True := by
  cpp_recipe?
  | [] 2 => constructor
  | [0] 0 => exact False
  | [1] by_hand
  guard_target =ₛ True
  trivial

end RecipeControls
