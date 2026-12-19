import Theseus.Logic.Normal
import Theseus.Library.Mini.HistorySource
import Theseus.Library.Mini.Implementation

/-! Link this independent translation unit against the same header. -/
namespace Theseus.Library.Mini.History

theorem linked : Header.Linked library historyProgram := by
  constructor <;> first | rfl | decide

theorem clientVerified : Logic.VerifiedMain historyProgram (· = 19) (fun _ => False) :=
  verify entry admissible valid (by decide) (Mini.implementation linked) (implementation linked)

theorem clientNormal : Logic.NormalResult historyProgram 19 := clientVerified.normal

end Theseus.Library.Mini.History
