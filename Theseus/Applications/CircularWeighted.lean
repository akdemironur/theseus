import Theseus.Applications.CircularMode
import Theseus.Library.Ring.Weighted

namespace Theseus.Applications.Circular
open Library.Ring Logic

theorem callerWeighted {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} (entry : initial p = initial weighted)
    (method : isMethod p unequalName = true)
    (library : API p V A I L) (recover : Recover V A) :
    VerifiedMain p (· = 50) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Circular
