import Theseus.Applications.RestoreDispatch
import Theseus.Library.Guard.Recovered

namespace checks
open Theseus Theseus.Logic Theseus.Framework.Resumption
open Theseus.Applications.Restoration Theseus.Library.Guard

/--
error: unsolved goals
case dispatch.raised.onTrue.rest.«examples/library/recovered.cpp:11:20»
api : AttemptAt recovered
⊢ Outcome.normal 38 = Outcome.normal 255 ∨ Outcome.normal 38 = Outcome.normal 193
-/
#guard_msgs in
example (api : AttemptAt recovered) :
    Prove recovered (fun _ o => o = .normal 255 ∨ o = .normal 193) := by
  cpp_client
  change (Outcome.normal 38 = .normal 255 ∨ Outcome.normal 38 = .normal 193)

/--
error: unsolved goals
case dispatch.returned.rest.«tests/fixtures/logic/restore.cpp:23:16»
api : Guard.AttemptSpec
⊢ Outcome.normal 83 = Outcome.normal 79
-/
#guard_msgs in
example (api : Guard.AttemptSpec) :
    Prove restore (fun _ o => o = .normal 79) := by
  cpp_client
  change Outcome.normal 83 = .normal 79

end checks
