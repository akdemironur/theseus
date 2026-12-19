import Theseus.Framework.Automatic.Mode
import Theseus.Applications.OwnerLedger
import Theseus.Library.Unique.ProgramA

namespace checks
open Theseus Theseus.Applications.Owning Theseus.Library.Unique Theseus.Framework.Automatic

@[cpp_ledger] def describe {p : Program} {V : View} (spec : Spec p V) : Provider p Item :=
  ⟨interface V, List.length, cleanup spec.destroy⟩

@[cpp_operation] theorem circular {p : Program} {V : View} {xs ys : List Item} {n cost : Nat}
    {s : Stmt} (_ops : Spec p V) (again : Command (interface V) p xs n s ys cost) :
    Command (interface V) p xs n s ys cost := again

/- A valid logical implication can still fail to make progress during proof search. -/
/-- error: «examples/library/unique_a.cpp:4:13»: cyclic operation rule for Theseus.Framework.Automatic.Command, expected a smaller source expression -/
#guard_msgs in
set_option maxHeartbeats 150000 in
example {V : View} (ops : Spec programA V) : Complete programA 42 := by
  cpp_client

end checks
