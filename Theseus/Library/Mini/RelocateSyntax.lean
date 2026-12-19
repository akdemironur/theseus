import Theseus.Library.Mini.Commit
import Theseus.Library.Mini.ReserveSyntax
import Theseus.Library.Mini.TrackedSyntax

/-! The two loops of reserve_move have different duties. The first
constructs zero-valued destinations. The second binds two references
before each destructive assignment. -/
namespace Theseus.Library.Mini.Relocate
open Source

def temporary := Stmt.seq [.decl ⟨"d30",ty,false⟩
  (.construct (info "130:16" ty) tableCtorName
    [deref "130:20" planTy (load "130:21" plan),Source.readVar "130:27" "d29"])]

def tmpSlot (pos : String) (index : Expr) :=
  Expr.binary (info pos ptrTy .lvalue) "[]" (refLoad "d30" pos data) index

def allocationTest := Expr.binary (info "131:12" .bool) "<" (refLoad "d30" "131:12" count)
  (load "131:20" count)
def check := checkAllocation "132:7"
def placeholder := Expr.newObj (info "133:25" ptrTy) none (some
  (.construct (info "133:29" trackedTy) trackedCtorName [
    .lit (info "133:37") 0,deref "133:40" planTy (load "133:41" plan)]))
def install := Stmt.eval (.cleanup (info "133:7" ptrTy .lvalue)
  (.binary (info "133:7" ptrTy .lvalue) "="
    (tmpSlot "133:7" (refLoad "d30" "133:16" count)) placeholder))
def increase := Stmt.eval (.binary (info "134:7" .int .lvalue) "+="
  (refField "d30" "134:7" count) (.lit (info "134:16") 1))
def allocateBody := Stmt.block [check,install,increase]
def allocateLoop := Stmt.loop allocationTest allocateBody .skip true

def index := Stmt.seq [.decl ⟨"d31",.int,false⟩ (.lit (info "136:13") 0)]
def guard := Expr.binary (info "137:12" .bool) "<" (Source.readVar "137:12" "d31") (load "137:16" count)
def destination := deref "138:22" trackedTy (Source.read "138:23" ptrTy
  (tmpSlot "138:23" (Source.readVar "138:32" "d31")))
def donor := element "139:22" "139:23" (Source.readVar "139:28" "d31")
def bindDst := Stmt.seq [.decl ⟨"d32",trackedTy,true⟩ destination]
def bindSrc := Stmt.seq [.decl ⟨"d33",trackedTy,true⟩ donor]
def lhs := addr "140:11" trackedTy (variableAt "140:7" "d32" trackedTy)
def rhs := Expr.cast (info "140:13" trackedTy .xvalue) "NoOp" (variableAt "140:36" "d33" trackedTy)
def assignment := Stmt.eval (.call (info "140:7" trackedTy .lvalue) trackedAssignName [lhs,rhs])
def advance := Stmt.eval (.binary (info "141:7" .int .lvalue) "+="
  (variableAt "141:7" "d31" .int) (.lit (info "141:12") 1))
def body := Stmt.block [bindDst,bindSrc,assignment,advance]
def loop := Stmt.loop guard body .skip true

def commit : Transfer.Commit :=
  ⟨"d34","d30","143:24","143:25","144:5","144:10","144:12","144:38"⟩
def rest := [temporary,allocateLoop,index,loop,commit.declaration,.eval commit.call]

theorem definition {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == reserveMoveName) = some (reserveMove rest) :=
  link.function rfl

end Theseus.Library.Mini.Relocate
