import Theseus.Applications.Growth.Body
import Theseus.Library.Mini.Links

/-! An open growth contract specialized to the unchanged linked vector
program. This declaration does not assert anything about main. -/
namespace Theseus.Applications.Rebuild
open Library.Mini

theorem measuredGrowth : Grow.Spec program concrete concretePlan Tracked.Members :=
  implementation linked

end Theseus.Applications.Rebuild
