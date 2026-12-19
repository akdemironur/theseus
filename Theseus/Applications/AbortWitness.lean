import Theseus.Library.Recovery.Child
import Theseus.Library.Recovery.Body
import Theseus.Examples

namespace Theseus.Applications.Recovery
open Library.Recovery

set_option maxRecDepth 32768

theorem childReached : OutcomeOf child (.normal 42) :=
  initial_sound (fuel := 250) (by decide +kernel)

theorem bodyReached : OutcomeOf body (.normal 24) :=
  initial_sound (fuel := 250) (by decide +kernel)

end Theseus.Applications.Recovery
