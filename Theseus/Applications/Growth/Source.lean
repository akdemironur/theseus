import Theseus.Framework.Projection
import Theseus.Library.Mini.Syntax

/-! Projections of the imported six-statement body. Function entry
checks the complete parameter list and lexical wrapper. Statement rules
retain every flag and operand. All names and expression sites come
from the selected definition. -/
namespace Theseus.Applications.Rebuild.Syntax
open Framework Framework.Part Library.Mini

def selected := cpp_select% (definition library growName)
def fn := selected.fn
def cap := cpp_select% (formal fn 1)
def tailArg := cpp_select% (formal fn 2)
def statements := cpp_select% (block fn.body)
def create := cpp_select% (statement fn.body 0)
def cursor := cpp_select% (statement fn.body 1)
def loop := cpp_select% (statement fn.body 2)
def takeLast := cpp_select% (statement fn.body 3)
def bindSelf := cpp_select% (statement fn.body 4)
def move := cpp_select% (statement fn.body 5)

def tmp := cpp_select% (binding create)
def idx := cpp_select% (binding cursor)
def plan := cpp_select% (operand tmp.2 0)
def owner := cpp_select% (operand plan 0)
def width := cpp_select% (operand tmp.2 1)

def condition := cpp_select% (test loop)
def limit := cpp_select% (operand condition 1)
def index := cpp_select% (operand condition 0)
def body := cpp_select% (statement loop 0)
def append := cpp_select% (do expression (← statement body 0))
def destination := cpp_select% (operand append 0)
def arg := cpp_select% (operand append 1)
def element := cpp_select% (operand arg 0)
def subscript := cpp_select% (descend element [0,0])
def position := cpp_select% (operand subscript 1)
def bump := cpp_select% (statement body 1)
def update := cpp_select% (expression bump)
def lhs := cpp_select% (operand update 0)
def rhs := cpp_select% (operand update 1)

def present := cpp_select% (test takeLast)
def last := cpp_select% (operand present 0)
def null := cpp_select% (operand present 1)
def extra := cpp_select% (do expression (← statement (← statement takeLast 0) 0))
def extraDest := cpp_select% (operand extra 0)
def extraArg := cpp_select% (operand extra 1)

def target := cpp_select% (binding bindSelf)
def assign := cpp_select% (expression move)
def destinationAddr := cpp_select% (operand assign 0)
def donor := cpp_select% (operand assign 1)
def receiver := cpp_select% (operand target.2 0)

theorem shape : fn = ⟨growName,[Source.receiver ty,⟨cap.id,.int,false⟩,⟨tailArg.id,ptrTy,false⟩],
    .void,.seq [.block statements],false⟩ := rfl

theorem find {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == growName) = some fn :=
  (selected.link link).found

end Theseus.Applications.Rebuild.Syntax
