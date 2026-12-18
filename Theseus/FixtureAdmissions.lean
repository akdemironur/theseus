import Theseus.FixtureRetry
import Theseus.FixtureOrdered
import Theseus.FixtureEscape

namespace Theseus.Fixture

theorem gap_rejected : ¬ CoreLife.Accepted gap :=
  CoreLife.rejection (by decide +kernel)

end Theseus.Fixture
