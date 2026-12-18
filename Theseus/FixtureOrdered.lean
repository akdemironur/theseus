import Theseus.FixturePrograms
import Theseus.FixtureReduction

namespace Theseus.Fixture
open CoreLife

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
theorem ordered_accepted : Accepted ordered := by
  refine ⟨by decide +kernel, reduce_sound (n := 1000) ?_⟩
  decide +kernel

end Theseus.Fixture
