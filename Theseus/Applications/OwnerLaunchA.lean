import Theseus.Applications.OwnerInput
import Theseus.Applications.OwnerRegistration

namespace Theseus.Applications.Owning
open Library.Unique Library.Unique.Caller

theorem callerA {p : Program} {V : View}
    (entry : EntryA p firstFile 42) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 42) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Owning
