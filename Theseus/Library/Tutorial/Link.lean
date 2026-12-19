import Theseus.Library.Tutorial.Body
import Theseus.Library.Tutorial.Client
import Theseus.Library.Tutorial.Program
import Theseus.Library.Tutorial.More

/-! Instantiate the same body and caller proofs twice. -/
namespace Theseus.Library.Tutorial
open Logic

theorem linked : Header.Linked library program := by
  constructor <;> first | rfl | decide

theorem entry : Entry program "examples/library/points.cpp" 11 := rfl

theorem verified : VerifiedMain program (· = 42) (fun _ => False) :=
  caller entry (by cpp_range) (by cpp_range) (implementation linked)

theorem safe : NormalResult program 42 := verified.normal

theorem more_linked : Header.Linked library more := by
  constructor <;> first | rfl | decide

theorem more_entry : Entry more "examples/library/points_more.cpp" 21 := rfl

theorem more_verified : VerifiedMain more (· = 72) (fun _ => False) :=
  caller more_entry (by cpp_range) (by cpp_range) (implementation more_linked)

theorem more_safe : NormalResult more 72 := more_verified.normal

end Theseus.Library.Tutorial
