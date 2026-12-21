import CompareCountdownDirect
import CompareCountdownManual
import CompareCountdownMatch
import EqualLink

/-! Reuse the original two client functions, selected entry and lifetime.
    Each invocation commits to only one method proof. -/
namespace Accumulator.Comparison
open Client Client.Capacity

theorem stepDirect : Complete Pair.equalStep 4 7 :=
  stepOpen (direct oneChecked.link) stepLifetime (by decide)

theorem stepManual : Complete Pair.equalStep 4 7 :=
  stepOpen (manual oneChecked.link) stepLifetime (by decide)

theorem stepMatched : Complete Pair.equalStep 4 7 :=
  stepOpen (matched oneChecked.link) stepLifetime (by decide)

theorem refuseDirect : Complete Pair.equalRefuse 10 8 :=
  refuseOpen (direct twoChecked.link) refuseLifetime (by decide)

theorem refuseManual : Complete Pair.equalRefuse 10 8 :=
  refuseOpen (manual twoChecked.link) refuseLifetime (by decide)

theorem refuseMatched : Complete Pair.equalRefuse 10 8 :=
  refuseOpen (matched twoChecked.link) refuseLifetime (by decide)

#print axioms stepDirect
#print axioms stepManual
#print axioms stepMatched
#print axioms refuseDirect
#print axioms refuseManual
#print axioms refuseMatched
end Accumulator.Comparison
