import tests.framework.lowering.Profile
import tests.framework.lowering.Witness
import Theseus.Logic.GuardRules

/-! Deterministic lengths between scheduling points, followed by the
two tail lengths. The first transition of each segment is implicit. -/
namespace Theseus.Tests.Lowering.Profiles
open Framework.Lower
open scoped Logic.Guard

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

local macro "close_intervals" : tactic =>
  `(tactic| (simp only [Profile.Checks]; repeat' first | guard_eq | apply And.intro))

theorem sumTwo : Profile (sum.entry (sumStore 2)) (.normal 2) 159 159 := by
  refine Profile.checked [10,14,16,17,14,20,14,16] 29 29 ?_
  close_intervals

theorem findTwo : Profile (find.entry (findStore (.num 2))) (.normal 2) 143 143 := by
  refine Profile.checked [6,14,8,19,14,20,14,8] 31 31 ?_
  close_intervals

theorem uninitialized : Profile (find.entry (findStore .uninit)) (.fault missing) 40 37 := by
  refine Profile.checked [6,14,8] 8 5 ?_
  close_intervals

theorem sumFallback : Profile (sum.entry (sumStore 15)) (.normal 14) 317 317 := by
  refine Profile.checked [10,14,16,17,14,20,14,16,17,14,16,17,14,16,17,14,16,17] 19 19 ?_
  close_intervals

theorem findSkipped : Profile (find.entry (findStore (.num 1))) (.normal 6) 281 281 := by
  refine Profile.checked [6,14,8,19,14,20,14,8,19,14,8,19,14,8,19,14,8,19] 17 17 ?_
  close_intervals

#print axioms sumTwo
#print axioms findTwo
#print axioms uninitialized
#print axioms sumFallback
#print axioms findSkipped
end Theseus.Tests.Lowering.Profiles
