import Theseus.Library.Mini.TrackedCreate
import Theseus.Library.Mini.Syntax

namespace Theseus.Library.Mini.Source

def appendArg := variableAt "59:27" "d16" trackedTy
def appendRight := Tracked.make (info "59:15").atLoc (info "59:19").atLoc trackedCopyName [appendArg]
def appendLeft := entry "59:5" (load "59:10" count)
def appendWrite := Stmt.eval (.cleanup (info "59:5" ptrTy .lvalue)
  (.binary (info "59:5" ptrTy .lvalue) "=" appendLeft appendRight))
def appendInc := Stmt.eval (.binary (info "60:5" .int .lvalue) "+=" (field "60:5" count)
  (.lit (info "60:10") 1))
def appendBody := [checkAllocation "58:5",appendWrite,appendInc]
def append : Func := ⟨appendName,[receiver ty,⟨"d16",trackedTy,true⟩],.void,
  .seq [.block appendBody],false⟩

theorem append_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == appendName) = some append := link.function rfl

end Theseus.Library.Mini.Source
