import Theseus.Applications.OwnerInput
import Theseus.Applications.OwnerRegistration

namespace checks
open Theseus Theseus.Library.Unique Theseus.Library.Unique.Caller Theseus.Applications.Owning

/--
error: unsolved goals
case body.tail.tail.tail
p : Program
V : View
entry : EntryA p firstFile 42
spec : Spec p V
⊢ 42 = 43
-/
#guard_msgs in
example {p : Program} {V : View} (entry : EntryA p firstFile 42) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 43) (fun _ => False) := by
  cpp_client

/--
error: unsolved goals
case body.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail.tail
p : Program
V : View
entry : EntryB p secondFile 10 20 22
spec : Spec p V
⊢ 20 = 22
-/
#guard_msgs in
example {p : Program} {V : View} (entry : EntryB p secondFile 10 20 22) (spec : Spec p V) :
    Logic.VerifiedMain p (· = 22) (fun _ => False) := by
  cpp_client

end checks
