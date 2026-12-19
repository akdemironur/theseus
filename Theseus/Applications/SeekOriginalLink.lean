import Theseus.Applications.SeekClient.Calls
import Theseus.Applications.Seek.Implementation
import Theseus.Library.Search.Entry
import Theseus.Library.Search.Links

namespace Theseus.Applications.SeekClient
open Library.Search Logic

theorem comparePointer : VerifiedMain pointer (· = 1) (fun _ => False) :=
  verify entryPointer pointerConditions (Seek.implementation linkPointer .int4)

theorem compareCursor : VerifiedMain cursor (· = 2) (fun _ => False) :=
  verify entryCursor cursorConditions (Seek.implementation linkCursor .uint2)

end Theseus.Applications.SeekClient
