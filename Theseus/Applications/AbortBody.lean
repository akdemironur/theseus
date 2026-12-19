import Theseus.Framework.FailedMode
import Theseus.Library.Recovery.Body

namespace Theseus.Applications.Recovery
open Library.Recovery Framework.Failure

theorem bodyFailure : Verified body ⟨["Inner","Outer"],["NestedPair"],31,24⟩ := by
  cpp_unwind

end Theseus.Applications.Recovery
