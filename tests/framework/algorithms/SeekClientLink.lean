import SeekInstances
import Theseus.Applications.SeekClient.Public
import Theseus.Library.Search.Links
import Theseus.Logic.Normal

/-! Close the existing open clients directly with the checked algorithm
    schema. No original implementation, linked theorem or interpreter
    witness is needed in this module. The guarded program calls both
    modes on the same unsigned four-cell array. -/
namespace Theseus.Tests.SeekSchema.Client
open Applications.SeekClient Library.Search Logic

theorem guardedLink : Header.Linked library guardedProgram := by
  constructor <;> first | rfl | decide

theorem verifiedPointer : VerifiedMain pointer (· = 1) (fun _ => False) :=
  pointerCaller (contract linkPointer .int4)

theorem verifiedCursor : VerifiedMain cursor (· = 2) (fun _ => False) :=
  cursorCaller (contract linkCursor .uint2)

theorem verifiedGuarded : VerifiedMain guardedProgram (· = 0) (fun _ => False) :=
  guardedCaller (contract guardedLink .uint4)

theorem safePointer : NormalResult pointer 1 := verifiedPointer.normal
theorem safeCursor : NormalResult cursor 2 := verifiedCursor.normal
theorem safeGuarded : NormalResult guardedProgram 0 := verifiedGuarded.normal

#print axioms guardedLink
#print axioms verifiedPointer
#print axioms verifiedCursor
#print axioms verifiedGuarded
#print axioms safePointer
#print axioms safeCursor
#print axioms safeGuarded

end Theseus.Tests.SeekSchema.Client
