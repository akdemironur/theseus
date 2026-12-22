import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.ProgramB

namespace InvokeCases.Isolated
open Theseus Theseus.Logic

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 32768 in
theorem Unique.caller {V} (contract : Library.Unique.Spec Library.Unique.programB V) :
    VerifiedMain Library.Unique.programB (· = 20) (fun _ => False) := by
  cpp_client

end InvokeCases.Isolated
