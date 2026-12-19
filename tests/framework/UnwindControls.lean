import Theseus.Library.Recovery.Child
import Theseus.Library.Recovery.Body
import Theseus.Framework.FailedMode

open Theseus.Library.Recovery Theseus.Framework.Failure

/--
error: unsolved goals
case failure.memberInventory
⊢ names child ["Reset"] = names child []
-/
#guard_msgs in
example : Verified child ⟨[],["Refuse","Batch"],40,42⟩ := by
  cpp_unwind
  change names child ["Reset"] = names child []

/--
error: unsolved goals
case failure.memberInventory
⊢ names child ["Reset"] = names child ["Reset", "Batch"]
-/
#guard_msgs in
example : Verified child ⟨["Reset","Batch"],["Refuse","Batch"],40,42⟩ := by
  cpp_unwind
  change names child ["Reset"] = names child ["Reset","Batch"]

/--
error: unsolved goals
case failure.restoredValue
⊢ 31 = 8
-/
#guard_msgs in
example : Verified body ⟨["Inner","Outer"],["NestedPair"],8,24⟩ := by
  cpp_unwind
  change (31 : Int) = 8

/--
error: unsolved goals
case failure.handlerResult
⊢ 24 = 25
-/
#guard_msgs in
example : Verified body ⟨["Inner","Outer"],["NestedPair"],31,25⟩ := by
  cpp_unwind
  case' failure.handlerResult b live =>
    clear live b
    change (24 : Int) = 25
