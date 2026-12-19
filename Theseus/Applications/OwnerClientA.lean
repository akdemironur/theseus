import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.ProgramA

namespace Theseus.Applications.Owning
open Library.Unique Framework.Automatic

theorem first {V : View} (spec : Spec programA V) : Complete programA 42 := by
  cpp_client

end Theseus.Applications.Owning
