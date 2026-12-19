import Theseus.Library.Queue.Public
import Theseus.Header
import Theseus.Library.Queue.Library

/-! Name the expressions of queue.hpp for use in symbolic execution.
The final equations check the complete imported declarations (including
locations), and lift the check to any executable linked to this header. -/

namespace Theseus.Library.Queue


namespace Source

def info (site : String) (cat : Cat := .prvalue) (t : Ty := .int) : Info :=
  ⟨t, cat, "examples/library/queue.hpp:" ++ site⟩

def readVar (site id : String) (t : Ty := .int) : Expr :=
  .cast (info site .prvalue t) "LValueToRValue" (.var (info site .lvalue t) id)

def field (site id : String) (t : Ty := .int) : Expr :=
  .member (info site .lvalue t)
    (.unary (info site .lvalue ty) "*" false (readVar site "this" (.ptr ty))) id

def readField (site id : String) (t : Ty := .int) : Expr :=
  .cast (info site .prvalue t) "LValueToRValue" (field site id t)

def index (site : String) (i : Expr) : Expr :=
  .binary (info site .lvalue) "[]" (readField site "d2" (.ptr .int)) i

def receiver : Param := ⟨"this", .ptr ty, false⟩
def data : Param := ⟨"d2", .ptr .int, false⟩
def capacity : Param := ⟨"d3", .int, false⟩
def head : Param := ⟨"d4", .int, false⟩
def count : Param := ⟨"d5", .int, false⟩
def record : Record := {name := cls, fields := [data, capacity, head, count]}

def ctorBody : List Stmt :=
  [.fieldInit data (readVar "11:34" "d0" (.ptr .int)),
   .fieldInit capacity (readVar "11:47" "d1"),
   .fieldInit head (.lit (info "11:56") 0),
   .fieldInit count (.lit (info "11:66") 0),
   .block []]

def ctor : Func :=
  ⟨ctorName, [receiver, ⟨"d0", .ptr .int, false⟩, ⟨"d1", .int, false⟩],
    .void, .seq ctorBody, false⟩

def retBool (site : String) (n : Int) : Stmt := .ret (some (.lit (info site .prvalue .bool) n))
def reject (guard : Expr) (site : String) : Stmt :=
  .branch guard (.block [retBool site 0]) .skip

def full : Expr :=
  .binary (info "14:9" .prvalue .bool) "==" (readField "14:9" "d5") (readField "14:18" "d3")

def tail : Expr :=
  .binary (info "15:10") "%"
    (.binary (info "15:11") "+" (readField "15:11" "d4") (readField "15:18" "d5"))
    (readField "15:27" "d3")

def fill : Stmt :=
  .eval (.binary (info "15:5" .lvalue) "=" (index "15:5" tail) (readVar "15:39" "d6"))

def increase : Stmt := .eval (.unary (info "16:5" .lvalue) "++" false (field "16:7" "d5"))
def pushBody : List Stmt := [reject full "14:35", fill, increase, retBool "17:12" 1]
def push : Func :=
  ⟨pushName, [receiver, ⟨"d6", .int, false⟩], .bool, .seq [.block pushBody], false⟩

def empty : Expr :=
  .binary (info "21:9" .prvalue .bool) "==" (readField "21:9" "d5") (.lit (info "21:18") 0)

def copy : Stmt :=
  .eval (.binary (info "22:5" .lvalue) "=" (.var (info "22:5" .lvalue) "d7")
    (.cast (info "22:11") "LValueToRValue" (index "22:11" (readField "22:16" "d4"))))

def nextHead : Expr :=
  .binary (info "23:12") "%"
    (.binary (info "23:13") "+" (readField "23:13" "d4") (.lit (info "23:20") 1))
    (readField "23:25" "d3")

def advance : Stmt := .eval (.binary (info "23:5" .lvalue) "=" (field "23:5" "d4") nextHead)
def decrease : Stmt := .eval (.unary (info "24:5" .lvalue) "--" false (field "24:7" "d5"))
def popBody : List Stmt := [reject empty "21:28", copy, advance, decrease, retBool "25:12" 1]
def pop : Func :=
  ⟨popName, [receiver, ⟨"d7", .int, true⟩], .bool, .seq [.block popBody], false⟩

def readSize := readField "28:29" "d5"
def sizeBody : List Stmt := [.ret (some readSize)]
def size : Func := ⟨sizeName, [receiver], .int, .seq [.block sizeBody], false⟩

variable {p : Program} (link : Header.Linked library p)

include link

theorem record_def : p.records.find? (·.name == cls) = some record := link.record rfl

theorem ctor_def : p.funcs.find? (·.name == ctorName) = some ctor := link.function rfl

theorem push_def : p.funcs.find? (·.name == pushName) = some push := link.function rfl

theorem pop_def : p.funcs.find? (·.name == popName) = some pop := link.function rfl

theorem size_def : p.funcs.find? (·.name == sizeName) = some size := link.function rfl

end Source
end Theseus.Library.Queue
