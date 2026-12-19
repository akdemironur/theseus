import Theseus.Applications.CircularMode
import Theseus.Library.Ring.WindowGuards

namespace Theseus.Applications.Circular
open Library.Ring

theorem originalWindow {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} {file : String} (entry : Client.Entry p file 3 (Client.Window.tail file))
    (library : Client.Provided p V A I L) : Logic.VerifiedMain p (· = 20) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Circular
