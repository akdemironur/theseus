import Theseus.Library.Bonus.Payment
import Theseus.Library.Bonus.PaymentAlt
import Theseus.Library.Execution

namespace Theseus.Applications.Settlement
open Library Library.Bonus

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

theorem witness : OutcomeOf payment (.normal 36) :=
  initial_sound (Execution.completed 900 (by decide +kernel))

theorem witnessAlt : OutcomeOf paymentAlt (.normal 36) :=
  initial_sound (Execution.completed 900 (by decide +kernel))

end Theseus.Applications.Settlement
