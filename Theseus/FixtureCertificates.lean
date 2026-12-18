import Theseus.FixtureWords

namespace Theseus.Fixture

set_option maxRecDepth 32768
set_option maxHeartbeats 40000000

theorem retry_check : checks retry 3 1000 retrySet = true := by decide +kernel
theorem ordered_check : checks ordered 3 1000 orderedSet = true := by decide +kernel
theorem escape_check : checks escape 3 1000 escapeSet = true := by decide +kernel
theorem gap_check : checks gap 3 1000 gapSet = true := by decide +kernel

end Theseus.Fixture
