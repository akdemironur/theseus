import Theseus.Framework.DischargePlan

namespace DischargeTests
open Lean Meta Elab Tactic

/-- Check rollback directly, apart from any failure combinator. -/
elab "reject_discharge " snippet:str " => " body:tacticSeq : tactic => do
  let original ← getGoals
  let g ← getMainGoal
  let target ← g.getType
  let tag ← g.getTag
  let some reason ← try
    withoutRecover <| evalTactic body
    pure none
  catch ex =>
    if ex.isInterrupt then throw ex
    pure (some (← ex.toMessageData.toString))
    | throwError "unexpectedly accepted discharge"
  unless reason.contains snippet.getString do
    throwError "unexpected diagnosis {reason}"
  unless original == (← getGoals) && !(← g.isAssignedOrDelayedAssigned) &&
      target.equal (← g.getType) && tag == (← g.getTag) do
    throwError "a failing recipe changed the goal"

theorem emptyFrontier : True → True := by
  cpp_discharge against (True → True) | intro x | exact x | fail

theorem singleton (a : Prop) : a → a := by
  cpp_discharge against (a → a) | intro h | apply id | exact h

theorem pair {a b : Prop} (ha : a) (hb : b) : True → a ∧ b := by
  cpp_discharge? against (True → a ∧ b)
  | intro _
  | constructor
  | assumption

theorem three (a : Prop) : a → a ∧ a ∧ a := by
  cpp_discharge? against (a → a ∧ a ∧ a)
  | intro h
  | (repeat' first | apply And.intro | fail)
  | exact h

theorem adjacent {a b : Prop} (ha : a) (hb : b) : (True → a ∧ b) ∧ b := by
  constructor
  reject_discharge "stale or unresolved" =>
    cpp_discharge against (True → b ∧ a) | fail | constructor | assumption
  reject_discharge "entry must produce one child" =>
    cpp_discharge against (True → a ∧ b) | exact fun _ => ⟨ha, hb⟩ | constructor | assumption
  reject_discharge "entry must produce one child" =>
    cpp_discharge against (True → a ∧ b) | intro _; constructor | assumption | assumption
  reject_discharge "route \"left.right\"" =>
    cpp_discharge against (True → a ∧ b) | intro _ | constructor | exact ha
  reject_discharge "leaf 2/2 at [0, 1]" =>
    cpp_discharge? against (True → a ∧ b) | intro _ | constructor | exact ha
  reject_discharge "leaf 1/2" =>
    cpp_discharge against (True → a ∧ b) | intro _ | constructor | apply id
  reject_discharge "discovery" =>
    cpp_discharge against (True → a ∧ b) | intro _ | fail "branch" | assumption
  cpp_discharge against (True → a ∧ b) | intro _ | constructor | assumption
  exact hb

def PairTree : Nat → Prop
  | 0 => True
  | n+1 => PairTree n ∧ PairTree n

theorem tree (n : Nat) : PairTree n := by
  induction n with
  | zero => trivial
  | succ _ ih => exact ⟨ih, ih⟩

theorem cutoff : True → PairTree 8 := by
  reject_discharge "exceeds 256 nodes" =>
    cpp_discharge against (True → PairTree 8) | intro _ | (repeat' apply And.intro) | trivial
  exact fun _ => tree 8

#print axioms emptyFrontier
#print axioms singleton
#print axioms pair
#print axioms cutoff
#print axioms three
#print axioms adjacent
end DischargeTests
