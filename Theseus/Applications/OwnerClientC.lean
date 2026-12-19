import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.Interleaved

namespace Theseus.Applications.Owning
open Library.Unique Framework.Automatic

theorem alternate {V : View} (spec : Spec interleaved V) : Complete interleaved 47 := by
  cpp_client

end Theseus.Applications.Owning
