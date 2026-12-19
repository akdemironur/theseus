import Theseus.Library.Mini.ClientSyntax
import Theseus.Library.Mini.Program

/-! Source correspondence for the full caller, including both guarded
handlers and the aliased append after rollback. -/
namespace Theseus.Library.Mini

def file : Caller.File :=
  let pos := fun row col : Nat => "examples/library/vector.cpp:" ++ toString row ++ ":" ++ toString col
  ⟨"d35","d36","d37","d38","d39","d40","d41",pos,pos 5 21,pos 6 22⟩

def input : Caller.Input := ⟨10,11,false,1,1,5,6,[5]⟩

set_option maxRecDepth 8192 in
theorem clientEntry : Caller.Entry program file input := by rfl

theorem clientValid : Caller.Valid file input := by
  constructor
  · decide
  · unfold Logic.Fits; decide
  · decide
  · decide
  · decide
  · intro n h
    obtain rfl := List.mem_singleton.mp h
    decide
  · decide

theorem clientAnswer : input.answer = 42 := rfl

end Theseus.Library.Mini
