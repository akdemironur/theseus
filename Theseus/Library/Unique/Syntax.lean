import Theseus.Library.Unique.Public
import Theseus.Library.Unique.Library
import Theseus.Header

/-! Complete declarations in unique_int.hpp, including the explicit
noexcept flags. Each definition is checked at the selected header slot. -/
namespace Theseus.Library.Unique.Source

def info (pos : String) (t := Ty.ptr .int) (c := Cat.prvalue) : Info :=
  ⟨t,c,"examples/library/unique_int.hpp:" ++ pos⟩

def readVar (pos id : String) (t := Ty.ptr .int) :=
  Expr.cast (info pos t) "LValueToRValue" (.var (info pos t .lvalue) id)

def self (pos : String) := readVar pos "this" (.ptr ty)

def objectAt (pos : String) :=
  Expr.unary (info pos ty .lvalue) "*" false (self pos)

def field (pos : String) :=
  Expr.member (info pos (.ptr .int) .lvalue) (objectAt pos) "d0"

def read (pos : String) :=
  Expr.cast (info pos) "LValueToRValue" (field pos)

def null (pos : String) :=
  Expr.cast (info pos) "NullToPointer" (.lit (info pos (.ptr .void)) 0)

def write (pos : String) (rhs : Expr) :=
  Stmt.eval (.binary (info pos (.ptr .int) .lvalue) "=" (field pos) rhs)

def dispose (pos operand : String) :=
  Stmt.eval (.deleteObj (info pos .void) false (read operand))

def releaseAt (pos id : String) :=
  Expr.call (info pos) releaseName [.unary (info pos (.ptr ty)) "&" false
    (.var (info pos ty .lvalue) id)]

def receiver : Param := ⟨"this",.ptr ty,false⟩
def data : Param := ⟨"d0",.ptr .int,false⟩
def record : Record := {name := cls, fields := [data], dtor := some dtorName}

def ctor (e : Expr) := Stmt.seq [.fieldInit data e,.block []]

def empty : Func := ⟨emptyName,[receiver],.void,
  ctor (null "6:30"),true⟩

def adopt : Func := ⟨adoptName,[receiver,⟨"d1",.ptr .int,false⟩],.void,
  ctor (readVar "7:45" "d1"),true⟩

def move : Func := ⟨moveName,[receiver,⟨"d2",ty,true⟩],.void,
  ctor (releaseAt "10:47" "d2"),true⟩

def different :=
  Expr.binary (info "12:9" .bool) "!=" (self "12:9")
    (.unary (info "12:17" (.ptr ty)) "&" false (.var (info "12:18" ty .lvalue) "d3"))

def transfer :=
  Expr.call (info "12:25" .void) resetName
    [.unary (info "12:25" (.ptr ty)) "&" false (objectAt "12:25"),releaseAt "12:31" "d3"]

def result := Expr.unary (info "13:12" ty .lvalue) "*" false (self "13:13")

def assignBody : List Stmt :=
  [.branch different (.block [.eval transfer]) .skip,.ret (some result)]

def assign : Func := ⟨assignName,[receiver,⟨"d3",ty,true⟩],ty,.seq [.block assignBody],true⟩

def getBody : List Stmt := [.ret (some (read "15:38"))]
def get : Func := ⟨getName,[receiver],.ptr .int,.seq [.block getBody],true⟩

def save := Stmt.seq [.decl ⟨"d4",.ptr .int,false⟩ (read "17:19")]
def releaseBody : List Stmt :=
  [save,write "18:5" (null "18:11"),.ret (some (readVar "19:12" "d4"))]
def release : Func := ⟨releaseName,[receiver],.ptr .int,.seq [.block releaseBody],true⟩

def resetBody : List Stmt := [dispose "22:5" "22:12",write "23:5" (readVar "23:11" "d5")]
def reset : Func := ⟨resetName,[receiver,⟨"d5",.ptr .int,false⟩],.void,.seq [.block resetBody],true⟩

def destroyBody : List Stmt := [dispose "25:27" "25:34"]
def destroy : Func := ⟨dtorName,[receiver],.void,.seq [.block destroyBody],true⟩

variable {p : Program} (link : Header.Linked library p)
include link

theorem record_def : p.records.find? (·.name == cls) = some record := link.record rfl

theorem empty_def : p.funcs.find? (·.name == emptyName) = some empty := link.function rfl
theorem adopt_def : p.funcs.find? (·.name == adoptName) = some adopt := link.function rfl
theorem move_def : p.funcs.find? (·.name == moveName) = some move := link.function rfl
theorem assign_def : p.funcs.find? (·.name == assignName) = some assign := link.function rfl
theorem get_def : p.funcs.find? (·.name == getName) = some get := link.function rfl
theorem release_def : p.funcs.find? (·.name == releaseName) = some release := link.function rfl
theorem reset_def : p.funcs.find? (·.name == resetName) = some reset := link.function rfl
theorem destroy_def : p.funcs.find? (·.name == dtorName) = some destroy := link.function rfl

end Theseus.Library.Unique.Source
