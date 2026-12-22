import tests.framework.lowering.JoinChecks
import tests.framework.lowering.Witness

/-! The sum crosses its limit on 0, 2, 5, 9 or 14. The final comparison
and falling out of the loop both return 14 with different step counts. -/
namespace Theseus.Tests.Lowering.Symbolic
open Framework.Lower
open scoped Profile

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def accumulate (x : Int) : Int × Nat :=
  if decide (0 ≥ x) then (0,73) else
  if decide (2 ≥ x) then (2,159) else
  if decide (5 ≥ x) then (5,209) else
  if decide (9 ≥ x) then (9,259) else
  if decide (14 ≥ x) then (14,309) else (14,317)

theorem sumBody (x : Int) :
    Profile (sum.entry (sumStore x)) (.normal (accumulate x).1)
      (accumulate x).2 (accumulate x).2 := by
  suffices Profile.Rest (sum.entry (sumStore x)) 0 (accumulate x) from this.2
  unfold accumulate
  profile_branch [10,14,16,7] (decide (0 ≥ x)) exit 21
  profile_branch [9,14,20,14,16,7] (decide (2 ≥ x)) exit 21
  profile_branch [9,14,16,7] (decide (5 ≥ x)) exit 21
  profile_branch [9,14,16,7] (decide (9 ≥ x)) exit 21
  profile_branch [9,14,16,7] (decide (14 ≥ x)) exit 21
  exact Profile.endAt [9] 19 rfl (by profile_edges)

#print axioms sumBody
end Theseus.Tests.Lowering.Symbolic
