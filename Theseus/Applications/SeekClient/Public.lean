import Theseus.Applications.SeekClient.Interface
import Theseus.Library.Search.Pointer
import Theseus.Library.Search.Cursor
import Theseus.Applications.SeekGuarded

/-! Both selections are proved without importing any callee bodies. -/
namespace Theseus.Applications.SeekClient
open Library.Search Logic

theorem pointerCaller (contract : Spec pointer Selection.int4.template) :
    VerifiedMain pointer (· = 1) (fun _ => False) := by cpp_client

theorem cursorCaller (contract : Spec cursor Selection.uint2.template) :
    VerifiedMain cursor (· = 2) (fun _ => False) := by cpp_client

theorem guardedCaller (contract : Spec guardedProgram Selection.uint4.template) :
    VerifiedMain guardedProgram (· = 0) (fun _ => False) := by cpp_client

end Theseus.Applications.SeekClient
