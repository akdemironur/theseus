import Theseus.Framework.Invoke
import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.ProgramB
import tests.framework.invoke.PointerView

namespace InvokeCases
open Theseus.Library.Unique Theseus.Applications.Owner

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768
cpp_invoke Unique (library, programB, releaseName, 1200, pointerView) :
  (fun p => Release p representation) => 20 under Spec

end InvokeCases
