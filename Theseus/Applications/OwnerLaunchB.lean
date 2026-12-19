import Theseus.Applications.OwnerInput
import Theseus.Applications.OwnerRegistration

namespace Theseus.Applications.Owning
open Library.Unique Library.Unique.Caller

theorem callerB {p : Program} {V : View}
    (entry : EntryB p secondFile 10 20 22) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 20) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Owning
