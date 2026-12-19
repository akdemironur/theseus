import Theseus.Applications.CellProgram
import Theseus.Applications.CellContract
import Theseus.Applications.StrideRuntime
import Theseus.Applications.StrideContract

open Theseus Theseus.Framework Theseus.Framework.Scoped
open Theseus.Applications.Protected Theseus.Applications.Protected.Native
open Theseus.Library.Concurrent.Cell

example (spec : Operation program "bump" effect) : client.Correct effect (· = 2) := by
  cpp_client

/-- error: "examples/library/cell.cpp:13:3": missing protected operation "bump" -/
#guard_msgs in
example : client.Correct effect (· = 2) := by cpp_client

/-- error: "examples/library/cell.cpp:13:3": ambiguous protected operation "bump" (2 matches) -/
#guard_msgs in
example (s : Operation program "bump" effect) (t : Operation program "bump" effect) :
    client.Correct effect (· = 2) := by cpp_client

/-- error: unsolved goals
case last.«examples/library/cell.cpp:27:10»
s : Operation program "bump" effect
⊢ iterate (fun x => if x < 2147483647 then x + 1 else x) (client.plan.layout runtime).count client.plan.start = 3 -/
#guard_msgs in
example (s : Operation program "bump" effect) : client.Correct effect (· = 3) := by cpp_client

example : (parse program {runtime with unlock := "lock_mutex"}).toOption.isNone = true := by
  decide +kernel
example : (parse program {runtime with operation := "different"}).toOption.isNone = true := by
  decide +kernel
example : (parse program {runtime with join := fun _ => runtime.join false}).toOption.isNone = true := by
  decide +kernel

namespace StrideTests
open Theseus.Applications

example (spec : Operation Stride.program "stride" Stride.effect) :
    Stride.client.Correct Stride.effect (· = 13) := by cpp_client

example : (parse Stride.program {Stride.runtime with worker := fun _ => "missing"}).toOption.isNone =
    true := by decide +kernel

-- Even with readable wrapper metadata, the primitive must stay external.
def shadowed : Program :=
  {Stride.program with funcs := Stride.program.funcs ++
    [⟨voidKey Stride.runtime.lock,[],.void,.block [],false⟩]}

example : (parse shadowed Stride.runtime).toOption.isSome = true := by decide +kernel
example : ¬ Nonempty (Framework.Scoped.Checked shadowed Stride.runtime) := by
  rintro ⟨w⟩
  have absent := w.entry.primitives
  change false = true at absent
  contradiction

end StrideTests
