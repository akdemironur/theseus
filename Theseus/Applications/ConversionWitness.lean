import Theseus.Library.Integral.IncrementProgram
import Theseus.Library.Integral.AdjustmentProgram
import Theseus.Examples

namespace Theseus.Applications.Integral
open Library.Integral

theorem reachedMax : OutcomeOf incrementProgram (.normal 42) :=
  initial_sound (fuel := 180) (by decide +kernel)

theorem reachedNegative : OutcomeOf adjustmentProgram (.normal 24) :=
  initial_sound (fuel := 180) (by decide +kernel)

end Theseus.Applications.Integral
