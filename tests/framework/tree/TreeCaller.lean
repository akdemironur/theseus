import Theseus.Framework.TreeContract
import Theseus.Framework.Store
import Theseus.Framework.RangeClientMode
import TreeProgram

/-! The client consumes only the public logical interface. The library
body theorem and its search are unavailable here. -/
namespace Theseus.Tests.TreeCaller
open Framework Framework.Tree Logic TreeInput

def exampleTree : Tree.Shape := .fork (.fork .empty .empty) (.fork .empty .empty)
def key := "_Z10visit_treePii"

theorem layout : entry exampleTree = [4,0,0,0,6,8,0,0,0,0] ∧
    result exampleTree = [3,0,0,0,6,8,0,0,0,0] := ⟨rfl,rfl⟩

def main := cpp_select% (definition program "main")
def first := cpp_select% (main.position 0)

def Entry (p : Program) := Theseus.initial p =
    .live [.exec (.block first.statements),.endCall "main" .int] [] {}

theorem caller {p : Program} (start : Entry p) (spec : Tree.Spec p key) :
    VerifiedMain p (· = 3) (fun _ => False) := by
  have request := spec exampleTree
  have actual : input exampleTree [4,0,0,0,6,8,0,0,0,0] :=
    ⟨rfl,by unfold small; decide⟩
  cpp_client

#print axioms caller
end Theseus.Tests.TreeCaller
