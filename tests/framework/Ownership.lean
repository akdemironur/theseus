import Theseus.Applications.OwnerRegistration
import Theseus.Library.Unique.ProgramA

namespace checks
open Theseus Theseus.Library.Unique Theseus.Framework.Automatic

/--
error: unsolved goals
case «examples/library/unique_a.cpp:7:10»
V : View
spec : Spec programA V
⊢ 42 = 43
-/
#guard_msgs in
example {V : View} (spec : Spec programA V) : Complete programA 43 := by
  cpp_client

/-- error: missing public interface -/
#guard_msgs in
example : Complete programA 42 := by
  cpp_automatic_start

/-- error: ambiguous registered contracts for programA -/
#guard_msgs in
example {V W : View} (left : Spec programA V) (right : Spec programA W) : Complete programA 42 := by
  cpp_automatic_start

end checks
