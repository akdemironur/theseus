import Theseus.Applications.Seek.Implementation
import Theseus.Applications.SeekClient.Public
import Theseus.Library.Search.Links
import Theseus.Logic.Normal

namespace Theseus.Applications.SeekClient
open Library.Search Logic

theorem linkGuarded : Header.Linked library guardedProgram := by
  constructor <;> first | rfl | decide

theorem verifiedPointer : VerifiedMain pointer (· = 1) (fun _ => False) :=
  pointerCaller (Seek.implementation linkPointer .int4)

theorem verifiedCursor : VerifiedMain cursor (· = 2) (fun _ => False) :=
  cursorCaller (Seek.implementation linkCursor .uint2)

theorem verifiedGuarded : VerifiedMain guardedProgram (· = 0) (fun _ => False) :=
  guardedCaller (Seek.implementation linkGuarded .uint4)

theorem safePointer : NormalResult pointer 1 := verifiedPointer.normal
theorem safeCursor : NormalResult cursor 2 := verifiedCursor.normal
theorem safeGuarded : NormalResult guardedProgram 0 := verifiedGuarded.normal

end Theseus.Applications.SeekClient
