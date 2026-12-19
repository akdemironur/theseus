import Theseus.Library.Mini.Discard
import Theseus.Library.Mini.Construction

namespace Theseus.Library.Mini.Source

def refField (id pos : String) (f : Param) :=
  Expr.member (info pos f.ty .lvalue) (variableAt pos id ty) f.id
def refLoad (id pos : String) (f : Param) := read pos f.ty (refField id pos f)
def reset (id d a n b c e : String) := [
  Stmt.eval (.binary (info d tableTy .lvalue) "=" (refField id d data) (null a tableTy)),
  Stmt.eval (.binary (info n .int .lvalue) "=" (refField id n count) (.lit (info b) 0)),
  Stmt.eval (.binary (info c .int .lvalue) "=" (refField id c capacity) (.lit (info e) 0))]
def moveReset := reset "d23" "83:5" "83:14" "84:5" "84:11" "85:5" "85:13"
def move : Func := ⟨moveName,[receiver ty,⟨"d23",ty,true⟩],.void,.seq [
  .fieldInit plan (refLoad "d23" "82:46" plan),.fieldInit data (refLoad "d23" "82:60" data),
  .fieldInit count (refLoad "d23" "82:71" count),
  .fieldInit capacity (refLoad "d23" "82:81" capacity),.block moveReset],true⟩

def compare := Expr.binary (info "89:9" .bool) "!=" (readVar "89:9" "this" (.ptr ty))
  (addr "89:17" ty (variableAt "89:18" "d24" ty))
def copyField (pos rhs : String) (f : Param) := Stmt.eval
  (.binary (info pos f.ty .lvalue) "=" (field pos f) (refLoad "d24" rhs f))
def takeFields := [
  copyField "92:7" "92:14" plan,copyField "93:7" "93:14" data,
  copyField "94:7" "94:11" count,copyField "95:7" "95:13" capacity]
def assignReset := reset "d24" "96:7" "96:16" "97:7" "97:13" "98:7" "98:15"
def assignSteps := discard "90:7" "91:7" "91:16" ++ takeFields ++ assignReset
def vectorReturn := Stmt.ret (some (deref "100:12" ty (readVar "100:13" "this" (.ptr ty))))
def vectorAssignBody := [Stmt.branch compare (.block assignSteps) .skip,vectorReturn]
def assign : Func := ⟨assignName,[receiver ty,⟨"d24",ty,true⟩],ty,.seq [.block vectorAssignBody],true⟩

variable {p : Program} (link : Header.Linked library p)
include link
theorem move_def : p.funcs.find? (·.name == moveName) = some move := link.function rfl
theorem assign_def : p.funcs.find? (·.name == assignName) = some assign := link.function rfl

end Theseus.Library.Mini.Source
