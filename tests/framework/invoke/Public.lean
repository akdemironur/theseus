import Theseus.Framework.RangeClientMode
import Theseus.Library.Tutorial.Contract
import Theseus.Library.Tutorial.Program
import Theseus.Applications.QueuePublic
import Theseus.Library.Queue.A
import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.ProgramB
import EraseInput

/-! Public-only repeat. None of the new operation views or provider
packages is imported. The companion compares exact caller types. -/
namespace InvokeCases.Public
open Theseus Theseus.Logic Theseus.Library

set_option maxHeartbeats 5000000
set_option maxRecDepth 32768

theorem award (spec : Tutorial.Spec Tutorial.program) :
    VerifiedMain Tutorial.program (· = 42) (fun _ => False) := by cpp_client

theorem erased (spec : Framework.Buffer.Contract erase "_Z9clear_allPii"
    (fun xs => xs.length ≤ 2147483647) (fun _ => 2) (fun xs => List.replicate xs.length 0)) :
    VerifiedMain erase (· = 17) (fun _ => False) := by cpp_client

theorem queue {V} (spec : Queue.Spec Queue.clientA V) :
    VerifiedMain Queue.clientA (· = 0) (fun _ => False) := by cpp_client

theorem unique {V} (spec : Unique.Spec Unique.programB V) :
    VerifiedMain Unique.programB (· = 20) (fun _ => False) := by cpp_client

end InvokeCases.Public
