import Theseus.Logic
import Theseus.Logic.Programs

open Theseus Theseus.Logic

-- Syntax evidence includes the callee and the initializer.
example : True := by
  have _loop : LoopSyntax bumpMany "bump_many" "bump" := by cpp_check_loop
  have _main : LoopMainSyntax bumpManyPrefix "bump_many" 38 2 := by cpp_check_counted_main
  fail_if_success have : LoopSyntax bumpMany "bump_many" "wrong" := by cpp_check_loop
  fail_if_success have : LoopMainSyntax bumpManyPrefix "bump_many" 39 2 := by cpp_check_counted_main
  trivial

-- Without the upper bound the generated range condition remains open.
example (n : Int) (fit : Fits n) (upper : n < 2147483647) :
    cpp_ref reference "bump" [n ↦ n+1] returns n+1 := by
  cpp_function
  cpp_store
  · guard_target = Fits (n+1)
    fail_if_success (clear upper; cpp_range)
    cpp_range
  cpp_return <;> rfl

-- The selected frame cannot be the argument itself.
example (spec : cpp_ref reference "bump" [40 ↦ 41] returns 41) :
    VerifiedMain reference (· = 82) (fun _ => False) := by
  cpp_main
  cpp_local x
  fail_if_success cpp_use spec framing x
  cpp_use spec
  cpp_finish

-- A different body can also be proved directly through the scalar API.
example (n : Int) (fit : Fits n) (upper : n < 2147483647) :
    cpp_ref bumpManyPrefix "bump" [n ↦ n+1] returns n+1 := by
  cpp_function
  cpp_return
  guard_target = Fits (n+1)
  cpp_range
