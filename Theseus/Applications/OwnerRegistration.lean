import Theseus.Framework.Automatic.Mode
import Theseus.Applications.OwnerTransfer

namespace Theseus.Applications.Owning
open Library.Unique Framework.Automatic

@[cpp_ledger] def provider {p : Program} {V : View} (spec : Spec p V) : Provider p Item :=
  ⟨interface V, List.length, cleanup spec.destroy⟩

attribute [cpp_operation] empty fresh move take get read self assign resetNew resetNull

end Theseus.Applications.Owning
