import Theseus.Applications.ChainCallerRegister
import Theseus.Library.IntList.Program

namespace Theseus.Applications.Lists
open Library.IntList Framework.Automatic

theorem first {V : View} (lists : Spec program V) : Complete program 42 := by
  cpp_client

end Theseus.Applications.Lists
