import tests.framework.invoke.isolated.IsolatedUnique
import Theseus.Framework.InvokeInstall
import tests.framework.invoke.Unique
import Theseus.Applications.OwnerCreate
import Theseus.Applications.OwnerMove
import Theseus.Applications.OwnerEnd

namespace InvokeCases.Isolated
open Theseus.Library.Unique Theseus.Applications.Owner

cpp_install Unique (programB, 20) : Spec programB representation from
  [Theseus.Applications.OwnerCreate, Theseus.Applications.OwnerBasic,
   Theseus.Applications.OwnerMove, Theseus.Applications.OwnerEnd]

end InvokeCases.Isolated
