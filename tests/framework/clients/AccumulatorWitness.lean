import ClientStepA
import ClientRefuseA
import ClientStepAlternative
import ClientRefuseAlternative
import Theseus.Library.Execution

/-! One independent reachability check on each native executable. No
    client theorem, representation, method or manual trace is an input. -/
namespace Accumulator.Client.Reachable
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem stepA : OutcomeOf Pair.clientStepA (.normal 4) :=
  Library.Execution.witness 256 (by decide +kernel)

theorem refuseA : OutcomeOf Pair.clientRefuseA (.normal 10) :=
  Library.Execution.witness 256 (by decide +kernel)

theorem stepAlternative : OutcomeOf Pair.clientStepAlternative (.normal 4) :=
  Library.Execution.witness 256 (by decide +kernel)

theorem refuseAlternative : OutcomeOf Pair.clientRefuseAlternative (.normal 10) :=
  Library.Execution.witness 256 (by decide +kernel)

#print axioms stepA
#print axioms refuseA
#print axioms stepAlternative
#print axioms refuseAlternative
end Accumulator.Client.Reachable
