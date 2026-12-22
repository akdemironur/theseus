import ScanPublic
import ScanProgram

/-! Only the one required operation is in scope at this caller. -/
namespace Theseus.Tests.WindowClient
open Library.Search Logic WalkInput

theorem caller (op : Loan program (Selection.int4.template,.object)) :
    VerifiedMain program (· = 2) (fun _ => False) := by cpp_client

end Theseus.Tests.WindowClient
