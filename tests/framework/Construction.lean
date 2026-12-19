import Theseus.Framework.Construct
import Theseus.Logic.ReturnRules
import Stamped

/-! Replay on the original and shifted, freshly linked translation. -/
open Theseus Theseus.Logic Theseus.Framework checks
namespace checks

def body := match (cpp_select% (definition stamped "main")).fn.body with
  | .block ss => ss
  | _ => []
def reservation := cpp_select% (construction stamped body[1]!)
def delta := cpp_select% (field stamped_declarations "stationery::Stamp" "delta")
def start : Memory := ({} : Memory).enter
def before : Memory :=
  match body[0]! with
  | .seq [.decl x (.lit i n)] =>
    ((start.reserveLocal x).bind fun (m,a) =>
      m.initScalar a (literal i n)).toOption.getD start
  | _ => start
def tail := (body.drop 2).map Instr.exec ++ [.leave,.endCall "main" .int]

theorem stampPrefix : ∃ out, To stamped (initial stamped) (.live tail [] out) ∧
    out.member (.loc ⟨2,0⟩) delta.field.id = .ok (.loc ⟨3,0⟩) ∧
    out.load (.loc ⟨3,0⟩) = .ok (.num 4) ∧ out.load (.loc ⟨1,0⟩) = .ok (.num 7) ∧
    out.actions = [(reservation.dtor,.loc ⟨2,0⟩)] := by
  have enter : To stamped (initial stamped) (.live (.exec body[1]! :: tail) [] before) := by
    refine Arguments.block.trans (Arguments.seq.trans ?_)
    apply Arguments.declLit <;> rfl'
  refine ⟨?result,?path,?post⟩
  case path =>
    refine enter.trans (w := []) ?_
    suffices run : Exec stamped body[1]! before ?result from run _ _
    cpp_construct
  case post => exact ⟨rfl,rfl,rfl,rfl⟩

end checks
