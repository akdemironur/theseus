import Theseus.Library.Guard.Recovered
import Theseus.Applications.BranchWitness

namespace Theseus.Applications.Restoration
open Library.Guard

set_option maxRecDepth 32768

theorem onThrow : OutcomeOf recovered (.normal 38) :=
  initial_sound (fuel := 250) (by decide +kernel)

theorem onReturn : OutcomeOf recovered (.normal 193) :=
  Reach.viaFork_sound (index := 3) (n := 250) (by decide +kernel)

end Theseus.Applications.Restoration
