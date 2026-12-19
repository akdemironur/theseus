import Theseus.Framework.FailedMode
import Theseus.Library.Recovery.Child

namespace Theseus.Applications.Recovery
open Library.Recovery Framework.Failure

theorem childFailure : Verified child ⟨["Reset"],["Refuse","Batch"],40,42⟩ := by
  cpp_unwind

end Theseus.Applications.Recovery
