import Theseus.Framework.Scheduled
import Theseus.Library.Concurrent.CellProgram

namespace Theseus.Applications.Protected.Native
open Framework.Scoped Library.Concurrent.Cell

def runtime : ABI where
  guard := "Guard"
  lock := "lock_mutex"
  unlock := "unlock_mutex"
  start second := if second then "start_second" else "start_first"
  join second := if second then "join_second" else "join_first"
  worker _ := "increment"
  operation := "bump"

def client := cpp_workers% program runtime

end Theseus.Applications.Protected.Native
