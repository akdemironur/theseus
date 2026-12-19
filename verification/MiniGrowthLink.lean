import Theseus.Library.Mini.GrowRules
import Theseus.Library.Mini.Links

/- Measurement-only specialization of the open growth rule. The original
   complete programs use a different sequence of public operations. -/
namespace Theseus.Library.Mini

theorem measuredGrowth : Grow.Spec program concrete concretePlan Tracked.Members :=
  Grow.implementation linked

end Theseus.Library.Mini
