import Theseus.Library.Mini.Syntax

namespace Theseus.Library.Mini.Source

def growTemp := Stmt.seq [.decl ⟨"d19",ty,false⟩
  (.construct (info "66:16" ty) tableCtorName
    [deref "66:20" planTy (load "66:21" plan),readVar "66:27" "d17"])]
def growIndex := Stmt.seq [.decl ⟨"d20",.int,false⟩ (.lit (info "67:13") 0)]
def copyGuard := Expr.binary (info "68:12" .bool) "<" (readVar "68:12" "d20") (load "68:16" count)
def tempAddress (pos : String) := addr pos ty (variableAt pos "d19" ty)
def copyArg := Expr.cast (info "69:18" trackedTy .lvalue) "NoOp"
  (element "69:18" "69:19" (readVar "69:24" "d20"))
def copyOne := Expr.call (info "69:7" .void) appendName [tempAddress "69:7",copyArg]
def copyInc := Stmt.eval (.binary (info "70:7" .int .lvalue) "+="
  (variableAt "70:7" "d20" .int) (.lit (info "70:12") 1))
def copyStep := Stmt.block [.eval copyOne,copyInc]
def copyLoop := Stmt.loop copyGuard copyStep .skip true
def lastTest := Expr.binary (info "72:9" .bool) "!=" (readVar "72:9" "d18" ptrTy) (null "72:17" ptrTy)
def lastCall := Expr.call (info "72:26" .void) appendName [tempAddress "72:26",
  deref "72:37" trackedTy (readVar "72:38" "d18" ptrTy)]
def growLast := Stmt.branch lastTest (.block [.eval lastCall]) .skip
def growSelf := Stmt.seq [.decl ⟨"d21",ty,true⟩ (deref "73:24" ty (readVar "73:25" "this" (.ptr ty)))]
def growAssign := Stmt.eval (.call (info "74:5" ty .lvalue) assignName
  [addr "74:10" ty (variableAt "74:5" "d21" ty),
    .cast (info "74:12" ty .xvalue) "NoOp" (variableAt "74:38" "d19" ty)])
def growBody := [growTemp,growIndex,copyLoop,growLast,growSelf,growAssign]
def grow : Func := ⟨growName,[receiver ty,⟨"d17",.int,false⟩,⟨"d18",ptrTy,false⟩],
  .void,.seq [.block growBody],false⟩

theorem grow_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == growName) = some grow := link.function rfl

end Theseus.Library.Mini.Source
