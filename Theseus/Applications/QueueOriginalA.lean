import Theseus.Applications.QueuePublic
import Theseus.Library.Queue.ChecksA

namespace Theseus.Applications.Bounded
open Library.Queue Library.Queue.Client Library.Queue.ClientA

theorem originalA {p : Program} {V : View}
    (entry : Entry p source 3 123 checks (.size 18)) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 0) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Bounded
