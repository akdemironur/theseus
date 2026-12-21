import StampClient
import StampProvider
import StampEdit
import RevisedMain
import Theseus.Logic.Normal

namespace Stamp
open Theseus Logic

theorem linked : Header.Linked library original := by constructor <;> first | rfl | decide
theorem relinked : Header.Linked revision changed := by constructor <;> first | rfl | decide
theorem stale : ¬ Header.Linked library changed := by
  intro h
  let adds (fs : List Func) := match fs.map Func.body with
    | [.block [.loop _ (.block [_, .eval (.binary _ "=" _ (.binary _ "+" _ _))]) _ _]] => true
    | _ => false
  have impossible : false = true := congrArg adds h.funcs
  cases impossible

theorem sameEntry : initial changed = initial original := rfl
theorem sameSignature : edited.signature = signature := rfl

theorem verified : VerifiedMain original (· = 42) (fun _ => False) :=
  consume rfl (install linked)
theorem updated : VerifiedMain changed (· = 42) (fun _ => False) :=
  consume sameEntry (reinstall relinked)

theorem safe : NormalResult original 42 := verified.normal
theorem safeEdit : NormalResult changed 42 := updated.normal

end Stamp
