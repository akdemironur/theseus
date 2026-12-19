import Theseus.Library.Tutorial.ClientSyntax

/-! This script uses only the public specification and its own source shape. -/
namespace Theseus.Library.Tutorial
open Logic

theorem caller {p : Program} {file : String} {n : Int}
    (entry : Entry p file n) (input : Fits n) (total : Fits ((n + 3) * 3))
    (spec : Spec p) : VerifiedMain p (· = (n + 3) * 3) (fun _ => False) := by
  refine Source.Main.begin entry ?_
  refine Source.Main.declare rfl (by rw [input_literal input]; rfl) ?_
  intro score
  cpp_use (spec n input (by cpp_range))
  cpp_finish

end Theseus.Library.Tutorial
