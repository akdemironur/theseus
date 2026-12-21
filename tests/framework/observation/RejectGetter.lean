import GetterData
import Observers

/-! A valid selection can be made in one table while the requested
endpoint names another. An applicable proof of the first is insufficient. -/
namespace Observers
open Theseus

/-- error: wrong declaration target -/
#guard_msgs in
example (sel : Selected a Pair.Edits.getA editedFieldA) : GoalA Pair.a Pair.Edits.getA.key :=
  reopen_decl% "getterA.dag.json" [Pair.editA, Pair.Edits.getA, editedFieldA, sel]

/-- error: wrong declaration target -/
#guard_msgs in
example (sel : Selected b Pair.Edits.getB editedFieldB) : GoalB Pair.b Pair.Edits.getB.key :=
  reopen_decl% "getterB.dag.json" [Pair.editB, Pair.Edits.getB, editedFieldB, sel]

/-- error: wrong declaration target -/
#guard_msgs in
example (sel : Selected a Pair.Edits.getA editedFieldA) : GoalA Pair.editA Pair.Edits.getB.key :=
  reopen_decl% "getterA.dag.json" [Pair.editA, Pair.Edits.getA, editedFieldA, sel]

end Observers
