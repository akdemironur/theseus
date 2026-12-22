import tests.framework.lowering.JoinChecks
import tests.framework.lowering.Witness

/-! Exact results for an arbitrary integer SearchKey field.
The cost table counts from the body, after reference binding. -/
namespace Theseus.Tests.Lowering.Symbolic
open Framework.Lower
open scoped Profile

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def search (x : Int) : Int × Nat :=
  if 0 == x then (0,63) else
  if 2 == x then (2,143) else
  if 3 == x then (3,187) else
  if 4 == x then (4,231) else
  if 5 == x then (5,275) else (6,281)

theorem searchBody (x : Int) :
    Profile (find.entry (findStore (.num x))) (.normal (search x).1) (search x).2 (search x).2 := by
  suffices Profile.Rest (find.entry (findStore (.num x))) 0 (search x) from this.2
  unfold search
  profile_branch [6,14,8,9] (0 == x) exit 21
  profile_branch [9,14,20,14,8,9] (2 == x) exit 21
  profile_branch [9,14,8,9] (3 == x) exit 21
  profile_branch [9,14,8,9] (4 == x) exit 21
  profile_branch [9,14,8,9] (5 == x) exit 21
  exact Profile.endAt [9] 17 rfl (by profile_edges)

#print axioms searchBody
end Theseus.Tests.Lowering.Symbolic
