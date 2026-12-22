import tests.framework.lowering.BranchProfile
import Theseus.Logic.GuardRules

/-! Check the comparison table from the goal, in source order. The segment
lengths after individual scheduling choices remain explicit inputs. -/
namespace Theseus.Framework.Lower.Profile
open scoped Logic.Guard

scoped macro "profile_edges" : tactic =>
  `(tactic| (simp only [joined,Checks]
             repeat' first | guard_eq | apply And.intro | exact True.intro))

scoped macro "profile_branch" n:term:max b:term:max "exit" k:term:max : tactic =>
  `(tactic| (refine branch $n $b (by profile_edges) (by guard_eq) ?_ ?_
             · intro h
               rw [ite_eq_left h]
               exact endAt [] $k rfl (by profile_edges)
             intro h
             rw [ite_eq_right (by rw [h]; decide)]))

end Theseus.Framework.Lower.Profile
