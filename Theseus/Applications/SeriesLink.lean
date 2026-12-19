import Theseus.Applications.Series.Public
import Theseus.Library.Mini.Implementation
import Theseus.Logic.Normal

namespace Theseus.Applications.Series
open Library Mini Logic

theorem linked : Header.Linked library historyProgram := by
  constructor <;> first | rfl | decide

theorem guardedLink : Header.Linked library historyGuard := by
  constructor <;> first | rfl | decide

theorem clientVerified : VerifiedMain historyProgram (· = 19) (fun _ => False) :=
  caller (Mini.implementation linked) (History.implementation linked)

theorem guardedVerified : VerifiedMain historyGuard (· = 41) (fun _ => False) :=
  branch (Mini.implementation guardedLink) (History.implementation guardedLink)

theorem clientNormal : NormalResult historyProgram 19 := clientVerified.normal
theorem guardedNormal : NormalResult historyGuard 41 := guardedVerified.normal

end Theseus.Applications.Series
