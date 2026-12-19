import Theseus.Applications.CircularMode
import Theseus.Library.Ring.Window

namespace Theseus.Applications.Circular
open Library.Ring Logic

theorem callerWindow {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} (entry : initial p = initial window)
    (library : API p V A I L) (recover : Recover V A) :
    VerifiedMain p (· = 20) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Circular
