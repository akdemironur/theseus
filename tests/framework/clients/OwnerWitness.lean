import ClientTransferB
import ClientRecoverB
import Theseus.Library.Execution

/-! Separate kernel checks of two executions. These proofs have no
    method contract, provider or universal client theorem as input. -/
namespace Owner.Reachable
open Theseus
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

theorem transfer : OutcomeOf Pair.clientTransferB (.normal 12) :=
  Library.Execution.witness 512 (by decide +kernel)

theorem recover : OutcomeOf Pair.clientRecoverB (.normal 18) :=
  Library.Execution.witness 512 (by decide +kernel)

#print axioms transfer
#print axioms recover
end Owner.Reachable
