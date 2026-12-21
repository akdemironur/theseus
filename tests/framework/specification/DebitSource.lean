import DebitProgram
import DebitContract

namespace Debit
open Theseus Logic Framework Framework.SpecCheck

def fn := cpp_select% (definition program (refName "debit"))
def caller := cpp_select% (definition program "main")

/-- Read the actual literal at the caller's int initialization. -/
def input : Option Int :=
  match caller.fn.body with
  | .block [.seq [.decl ⟨id,.int,false⟩ (.lit _ n)],
      .seq [.decl ⟨out,.int,false⟩ (.call _ key [.var _ arg])],
      .ret (some (.cast _ "LValueToRValue" (.var _ result)))] =>
    if arg == id && out == result && key == fn.key then some n else none
  | _ => none

def source : SpecCheck.Source Int Int where
  program := program
  selected := fn
  index := 0
  bound n := input = some n
  result := id
  history _ _ := True

theorem selected : input = some 5 := rfl

end Debit
