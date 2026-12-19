import Theseus.Logic
import Theseus.Logic.Programs

namespace Theseus.Logic.Counter
open Object

/-- The client sees only a logical location and two public operations.
The body of advance is checked by reference lookup at the first rule. -/
theorem advance_client {c : View} (bump : IncSpec counter c) (get : ReadSpec counter c) :
    AdvanceSpec counter c := by
  intro n lo hi
  have mid : Fits (n+1) := by cpp_range
  cpp_object_function
  cpp_method (bump n lo mid)
  cpp_method (bump (n+1) mid (by cpp_range))
  rw [show n+1+1 = n+2 by omega]
  cpp_method (get (n+2) hi)

end Theseus.Logic.Counter
