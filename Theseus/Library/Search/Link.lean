import Theseus.Library.Search.Entry
import Theseus.Library.Search.Client
import Theseus.Library.Search.Links
import Theseus.Library.Search.Implementation
import Theseus.Logic.Normal

/-! The two imported callers use the same open proof, with a match
on repeated values and a miss at the one-past endpoint respectively. -/
namespace Theseus.Library.Search
open Caller Logic

theorem verifiedPointer : VerifiedMain pointer (· = 1) (fun _ => False) :=
  Caller.verify entryPointer pointerConditions (implementation linkPointer .int4)

theorem verifiedCursor : VerifiedMain cursor (· = 2) (fun _ => False) :=
  Caller.verify entryCursor cursorConditions (implementation linkCursor .uint2)

theorem safePointer : NormalResult pointer 1 := verifiedPointer.normal
theorem safeCursor : NormalResult cursor 2 := verifiedCursor.normal

end Theseus.Library.Search
