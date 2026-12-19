import Theseus.Applications.StopStrict
import Theseus.Applications.StopPermitted
import Theseus.Applications.StopGate
import Theseus.Applications.StopDeclined
import Theseus.Examples

namespace Theseus.Applications.Stop
set_option maxRecDepth 32768

theorem strictReached : OutcomeOf strict (.terminated "exception escaped a non-throwing function") :=
  initial_sound (fuel := 150) (by decide +kernel)

theorem gateReached : OutcomeOf gate (.terminated "exception escaped a non-throwing function") :=
  initial_sound (fuel := 150) (by decide +kernel)

theorem permittedReached : OutcomeOf permitted (.normal 38) :=
  initial_sound (fuel := 150) (by decide +kernel)

theorem declinedReached : OutcomeOf declined (.normal 34) :=
  initial_sound (fuel := 150) (by decide +kernel)

end Theseus.Applications.Stop
