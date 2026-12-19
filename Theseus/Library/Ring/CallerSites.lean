import Theseus.Library.Ring.LiteralPush
import Theseus.Library.Ring.Window
import Theseus.Library.Ring.Weighted

/-! Source checks for the two independent declarations and all four
literal pushes. The remaining statements stay exactly as imported. -/
namespace Theseus.Library.Ring.Client

def body (p : Program) : List Stmt :=
  match p.funcs.find? (·.name == "main") with
  | some {body := .block ss,..} => ss
  | _ => []

def windowFile := "examples/library/window.cpp"
def weightedFile := "examples/library/weighted.cpp"

theorem entryWindow : Entry window windowFile 3 ((body window).drop 2) := rfl

theorem entryWeighted : Entry weighted weightedFile 4 ((body weighted).drop 2) := rfl

theorem literalsWindow :
    (body window).drop 3 = literals windowFile 7 [10,20,30,40] ++ (body window).drop 7 := rfl

end Theseus.Library.Ring.Client
