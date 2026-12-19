import Theseus.Applications.ReversePublic
import Theseus.Library.Reverse.Program

namespace Theseus.Applications.Range
open Framework Framework.Buffer Library.Reverse Logic

theorem caller (spec : Spec program "_Z7reversePii") :
    VerifiedMain program (· = 42) (fun _ => False) := by
  cpp_client

end Theseus.Applications.Range
