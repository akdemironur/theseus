import Theseus.Applications.CircularMode
import Theseus.Library.Ring.WeightedSource

namespace Theseus.Applications.Circular
open Library.Ring

theorem originalWeighted {p : Program} {V : View} {A : Attachment} {I : IteratorView}
    {L : IteratorLifetime I} {file : String} (entry : Client.Entry p file 4 (Client.Weighted.tail file))
    (method : isMethod p unequalName = true)
    (library : Client.Provided p V A I L) : Logic.VerifiedMain p (· = 50) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Circular
