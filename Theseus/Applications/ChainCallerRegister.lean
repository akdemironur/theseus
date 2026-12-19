import Theseus.Framework.Automatic.Mode
import Theseus.Applications.ChainCallerRead

namespace Theseus.Applications.Lists
open Library.IntList Framework.Automatic

@[cpp_ledger] def provider {p : Program} {V : View} (spec : Spec p V) : Provider p Binding :=
  ⟨(table V).book, (table V).charge, Table.Destructor.cleanup (discharge spec.destroy)⟩

attribute [cpp_operation] declare scalar push clear empty reverse pop early read

end Theseus.Applications.Lists
