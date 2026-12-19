import Theseus.Applications.QueuePublic
import Theseus.Library.Queue.ChecksB

namespace Theseus.Applications.Bounded
open Library.Queue Library.Queue.Client Library.Queue.ClientB

theorem originalB {p : Program} {V : View}
    (entry : Entry p source 2 0 checks (.out 12)) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 20) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Bounded
