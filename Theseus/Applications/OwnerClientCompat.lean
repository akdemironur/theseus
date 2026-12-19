import Theseus.Applications.OwnerClientLink
import Theseus.Library.Unique.Return

/-! Type comparison only. The cleanup-aware continuation reaches the same
pre-final state as the launch contract. -/
namespace Theseus.Applications.Owning
open Logic Library Library.Unique

theorem originalA : Caller.Complete programA 42 := completeA
theorem originalB : Caller.Complete programB 20 := completeB

end Theseus.Applications.Owning
