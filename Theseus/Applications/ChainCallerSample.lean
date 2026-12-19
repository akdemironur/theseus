import Theseus.Applications.ChainCallerRegister
import Theseus.Library.IntList.Interleaved

namespace Theseus.Applications.Lists
open Library.IntList Framework.Automatic

theorem second {V : View} (lists : Spec interleaved V) : Complete interleaved 17 := by
  cpp_client

end Theseus.Applications.Lists
