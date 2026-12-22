import ScanCaller
import ScanInstall

/-! The only contract supplied to the open caller is the linked int[4]
iterator invocation. Its proof remains a parameter. -/
namespace Theseus.Tests.WindowClient
open WalkInput Framework InferScan Library.Search Logic

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem bind (op : LinkedCall) : Loan program (Selection.int4.template,.object) := by
  intro γ m k vs w xs
  exact op linked

theorem close (op : LinkedCall) : VerifiedMain program (· = 2) (fun _ => False) :=
  caller (bind op)

end Theseus.Tests.WindowClient
