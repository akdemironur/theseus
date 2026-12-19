import Theseus.Framework.BoundaryMode
import Theseus.Applications.StopStrict
import Theseus.Applications.StopGate
import Theseus.Applications.StopPermitted
import Theseus.Applications.StopDeclined

open Theseus.Applications.Stop Theseus.Framework.Boundary

/--
error: unsolved goals
case exceptionPolicy.«tests/framework/strict.cpp:1:25»
⊢ Result.stopped reason = Result.caught 38
-/
#guard_msgs in
example : Verified strict 38 (.caught 38) := by cpp_boundary

/--
error: unsolved goals
case exceptionPolicy.«tests/framework/gate.cpp:1:25»
⊢ Result.stopped reason = Result.stopped "no matching handler"
-/
#guard_msgs in
example : Verified gate 17 (.stopped "no matching handler") := by cpp_boundary

/--
error: unsolved goals
case exceptionPolicy.«tests/framework/declined.cpp:1:25»
⊢ Result.caught 34 = Result.stopped reason
-/
#guard_msgs in
example : Verified declined 17 (.stopped reason) := by
  cpp_boundary
  change Result.caught 34 = Result.stopped reason

/--
error: unsolved goals
case throwValue.«tests/framework/permitted.cpp:1:25»
⊢ 37 + 1 = 39
-/
#guard_msgs in
example : Verified permitted 39 (.caught 38) := by cpp_boundary

example (z : Int) (claim : 37 + 1 = z) : Verified strict z (.stopped reason) ∧ z = 38 := by
  constructor
  · cpp_boundary
    exact claim
  · omega
