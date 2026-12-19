import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.ProgramB

namespace Theseus.Applications.Owning
open Library.Unique Framework.Automatic

theorem second {V : View} (spec : Spec programB V) : Complete programB 20 := by
  cpp_client

end Theseus.Applications.Owning
