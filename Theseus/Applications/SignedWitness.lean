import Theseus.Applications.SignedProgram
import Theseus.Run

namespace Theseus.Applications

set_option maxRecDepth 32768 in
theorem signedWitness : OutcomeOf signedProgram (.normal 20) :=
  initial_sound (fuel := 160) (by rfl)

end Theseus.Applications
