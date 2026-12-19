import Theseus.Library.Mini.ReserveSyntax

/-! Decompose the linked push_back definition at the two capacity
checks, the local capacity declaration, and the nested calls. -/
namespace Theseus.Library.Mini.Source

def pushArg (pos : String) := variableAt pos "d26" trackedTy
def pushPlan := read "109:9" (.ptr planTy)
  (.member (info "109:9" (.ptr planTy) .lvalue) (pushArg "109:9") "d6")
def pushMismatch := Expr.binary (info "109:9" .bool) "!=" pushPlan (load "109:19" plan)
def pushThrow (pos lit : String) (n : Int) :=
  Stmt.block [.eval (.raise (info pos .void) (some (.lit (info lit) n)))]
def pushCheck := Stmt.branch pushMismatch (pushThrow "109:25" "109:31" 74) .skip
def pushSpace := Expr.binary (info "110:9" .bool) "<" (load "110:9" count) (load "110:13" capacity)
def pushAppend := Expr.call (info "111:7" .void) appendName
  [addr "111:7" ty (self "111:7"),pushArg "111:14"]
def pushFast := Stmt.branch pushSpace (.block [.eval pushAppend,.ret none]) .skip
def pushLimit := Expr.binary (info "114:9" .bool) "==" (load "114:9" count) (.lit (info "114:14") limit)
def pushLength := Stmt.branch pushLimit (pushThrow "114:23" "114:29" 73) .skip
def pushDouble := Expr.binary (info "115:16") "*" (.lit (info "115:16") 2) (load "115:20" count)
def pushNext := Stmt.seq [.decl ⟨"d27",.int,false⟩ pushDouble]
def pushAdjust (pos op lit assign rhs : String) (a b : Int) :=
  Stmt.branch (countTest pos op "d27" (.lit (info lit) a))
    (.block [.eval (.binary (info assign .int .lvalue) "=" (variableAt assign "d27" .int)
      (.lit (info rhs) b))]) .skip
def pushOne := pushAdjust "116:9" "==" "116:17" "116:20" "116:27" 0 1
def pushClamp := pushAdjust "117:9" ">" "117:16" "117:25" "117:32" limit limit
def pushCall := Expr.call (info "118:5" .void) growName
  [addr "118:5" ty (self "118:5"),readVar "118:19" "d27",addr "118:25" trackedTy (pushArg "118:26")]
def pushGrowth := [pushNext,pushOne,pushClamp,.eval pushCall]
def pushSlow := pushLength :: pushGrowth
def pushBody := pushCheck :: pushFast :: pushSlow
def push : Func := ⟨pushName,[receiver ty,⟨"d26",trackedTy,true⟩],.void,.seq [.block pushBody],false⟩

theorem push_def {p : Program} (link : Header.Linked library p) :
    p.funcs.find? (·.name == pushName) = some push := link.function rfl

end Theseus.Library.Mini.Source
