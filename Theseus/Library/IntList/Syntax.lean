import Theseus.Header
import Theseus.Library.IntList.Model
import Theseus.Library.IntList.Library

/-! The method proofs apply to any native translation linked to the full
unchanged header. Each AST, parameter, source location and noexcept flag
is checked against the imported declaration. -/
namespace Theseus.Library.IntList.Source

def info (site : String) (t := ptrTy) (cat := Cat.prvalue) : Info :=
  ⟨t,cat,"examples/library/int_list.hpp:" ++ site⟩

def readVar (site id : String) (t := ptrTy) :=
  Expr.cast (info site t) "LValueToRValue" (.var (info site t .lvalue) id)

def objectAt (site : String) :=
  Expr.unary (info site ty .lvalue) "*" false (readVar site "this" (.ptr ty))

def head (site : String) := Expr.member (info site ptrTy .lvalue) (objectAt site) "d4"
def read (site : String) := Expr.cast (info site) "LValueToRValue" (head site)
def null (site : String) := Expr.cast (info site) "NullToPointer" (.lit (info site (.ptr .void)) 0)
def test (site op rhs : String) := Expr.binary (info site .bool) op (read site) (null rhs)

def select (site id field : String) (t := ptrTy) :=
  Expr.member (info site t .lvalue)
    (.unary (info site nodeTy .lvalue) "*" false (readVar site id)) field

def next (site id : String) :=
  Expr.cast (info site) "LValueToRValue" (select site id "d3")

def assign (site : String) (l r : Expr) (t := ptrTy) :=
  Stmt.eval (.binary (info site t .lvalue) "=" l r)

def localPtr (id : String) (e : Expr) := Stmt.seq [.decl ⟨id,ptrTy,false⟩ e]
def dispose (site operand id : String) :=
  Stmt.eval (.deleteObj (info site .void) false (readVar operand id))

def receiver : Param := ⟨"this",.ptr ty,false⟩
def ptr : Param := ⟨"d4",ptrTy,false⟩
def data : Param := ⟨"d2",.int,false⟩
def link : Param := ⟨"d3",ptrTy,false⟩
def record : Record := {name := cls, fields := [ptr], dtor := some dtorName}
def element : Record := {name := nodeCls, fields := [data,link]}

def ctor : Func := ⟨ctorName,[receiver],.void,.seq [.fieldInit ptr (null "12:29"),.block []],true⟩
def nodeCtor : Func := ⟨nodeCtorName,[⟨"this",.ptr nodeTy,false⟩,⟨"d0",.int,false⟩,⟨"d1",ptrTy,false⟩],
  .void,.seq [.fieldInit data (readVar "6:55" "d0" .int),
    .fieldInit link (readVar "6:64" "d1"),.block []],true⟩

def emptyBody : List Stmt := [.ret (some (test "15:40" "==" "15:48"))]
def empty : Func := ⟨emptyName,[receiver],.bool,.seq [.block emptyBody],true⟩

def makeNode := Expr.newObj (info "17:12") none
  (some (.construct (info "17:16" nodeTy) nodeCtorName [readVar "17:28" "d5" .int,read "17:35"]))

def pushBody : List Stmt :=
  [.eval (.cleanup (info "17:5" ptrTy .lvalue)
    (.binary (info "17:5" ptrTy .lvalue) "=" (head "17:5") makeNode))]
def push : Func := ⟨pushName,[receiver,⟨"d5",.int,false⟩],.void,.seq [.block pushBody],false⟩

def popTest := test "20:9" "==" "20:17"
def popFail := Stmt.ret (some (.lit (info "20:33" .bool) 0))
def popSuccess : List Stmt :=
  [localPtr "d7" (read "21:25"),
   assign "22:5" (.var (info "22:5" .int .lvalue) "d6")
     (.cast (info "22:11" .int) "LValueToRValue" (select "22:11" "d7" "d2" .int)) .int,
   assign "23:5" (head "23:5") (next "23:12" "d7"),
   dispose "24:5" "24:12" "d7",.ret (some (.lit (info "25:12" .bool) 1))]
def popBody : List Stmt := .branch popTest (.block [popFail]) .skip :: popSuccess
def pop : Func := ⟨popName,[receiver,⟨"d6",.int,true⟩],.bool,.seq [.block popBody],true⟩

def revTest := test "29:12" "!=" "29:20"
def revSteps : List Stmt :=
  [localPtr "d9" (read "30:27"),
   assign "31:7" (head "31:7") (next "31:14" "d9"),
   assign "32:7" (select "32:7" "d9" "d3") (readVar "32:20" "d8"),
   assign "33:7" (.var (info "33:7" ptrTy .lvalue) "d8") (readVar "33:14" "d9")]
def revBody : List Stmt :=
  [localPtr "d8" (null "28:25"),.loop revTest (.block revSteps) .skip true,
   assign "35:5" (head "35:5") (readVar "35:12" "d8")]
def reverse : Func := ⟨reverseName,[receiver],.void,.seq [.block revBody],true⟩

def clearTest := test "38:12" "!=" "38:20"
def clearSteps : List Stmt :=
  [localPtr "d10" (read "39:27"),
   assign "40:7" (head "40:7") (next "40:14" "d10"),
   dispose "41:7" "41:14" "d10"]
def clearBody : List Stmt := [.loop clearTest (.block clearSteps) .skip true]
def clear : Func := ⟨clearName,[receiver],.void,.seq [.block clearBody],true⟩

def destroyBody : List Stmt := [.eval (.call (info "44:25" .void) clearName
  [.unary (info "44:25" (.ptr ty)) "&" false (objectAt "44:25")])]
def destroy : Func := ⟨dtorName,[receiver],.void,.seq [.block destroyBody],true⟩

variable {p : Program} (h : Header.Linked library p)
include h

theorem record_def : p.records.find? (·.name == cls) = some record := h.record rfl
theorem element_def : p.records.find? (·.name == nodeCls) = some element := h.record rfl
theorem ctor_def : p.funcs.find? (·.name == ctorName) = some ctor := h.function rfl
theorem nodeCtor_def : p.funcs.find? (·.name == nodeCtorName) = some nodeCtor := h.function rfl
theorem empty_def : p.funcs.find? (·.name == emptyName) = some empty := h.function rfl
theorem push_def : p.funcs.find? (·.name == pushName) = some push := h.function rfl
theorem pop_def : p.funcs.find? (·.name == popName) = some pop := h.function rfl
theorem reverse_def : p.funcs.find? (·.name == reverseName) = some reverse := h.function rfl
theorem clear_def : p.funcs.find? (·.name == clearName) = some clear := h.function rfl
theorem destroy_def : p.funcs.find? (·.name == dtorName) = some destroy := h.function rfl

end Theseus.Library.IntList.Source
