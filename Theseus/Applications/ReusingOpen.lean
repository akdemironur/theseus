import Theseus.Applications.ReusingInput
import Theseus.Library.Mini.Program

namespace Theseus.Applications.Reusing
open Framework Logic Library.Mini

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem caller {c : Caller.Views} (ops : Caller.Spec program c) :
    VerifiedMain program (· = 42) (fun _ => False) := by
  apply checked ops (cpp_select% (inspect program)) <;> rfl

end Theseus.Applications.Reusing
