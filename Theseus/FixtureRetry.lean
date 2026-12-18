import Theseus.FixtureOrdered

/- Build the two normal-exit certificates in sequence to limit peak memory. -/

namespace Theseus.Fixture
open CoreLife

set_option maxRecDepth 32768 in
set_option maxHeartbeats 500000000 in
theorem retry_accepted : Accepted retry := by
  refine ⟨by decide +kernel, reduce_sound (n := 1000) ?_⟩
  decide +kernel

end Theseus.Fixture
