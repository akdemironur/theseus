import Theseus.Framework.Scheduled
import Theseus.Applications.StrideProgram

namespace Theseus.Applications.Stride
open Framework Framework.Scoped

def runtime : ABI where
  guard := "Token"
  lock := "enter_room"
  unlock := "exit_room"
  start second := if second then "launch_pair" else "launch_tick"
  join second := if second then "wait_pair" else "wait_tick"
  worker second := if second then "twice" else "tick"
  operation := "stride"

def client := cpp_workers% program runtime

end Theseus.Applications.Stride
