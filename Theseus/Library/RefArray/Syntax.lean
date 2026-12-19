import Theseus.Library.RefArray.Public

/-! One declaration dictionary for the selected instantiations. All
positions refer to the defining header, including the four calls to
the same specialization of `slot`. -/
namespace Theseus.Library.RefArray

structure Symbols where
  index : String
  offset : String
  arg : String
  tmp : String

structure Symbols.Fresh (s : Symbols) : Prop where
  index : s.index ≠ "this"
  offset : s.offset ≠ "this"
  tmp : s.tmp ≠ s.arg
  arg : s.arg ≠ "this"

namespace Source
variable (d : Template)

def info (pos : String) (t : Ty) (cat := Cat.prvalue) : Info :=
  ⟨t,cat,"examples/library/ref_array.hpp:" ++ pos⟩
def var (pos id : String) (t : Ty) := Expr.var (info pos t .lvalue) id
def load (pos : String) (t : Ty) (e : Expr) := Expr.cast (info pos t) "LValueToRValue" e
def lit (pos : String) (n : Nat) := Expr.lit (info pos .int) n
def ret (e : Expr) := Stmt.seq [.block [.ret (some e)]]

def receiver : Param := ⟨"this",.ptr d.ty,false⟩
def self (pos : String) := Expr.unary (info pos d.ty .lvalue) "*" false
  (load pos (.ptr d.ty) (var pos "this" (.ptr d.ty)))
def data (pos : String) := load pos d.dataTy
  (.member (info pos d.dataTy .lvalue) (self d pos) d.field)
def index (id pos argPos : String) := Expr.binary (info pos d.ptr .lvalue) "[]"
  (data d pos) (load argPos .int (var argPos id .int))

def size : Func := ⟨d.sizeFn,[receiver d],.int,ret (lit "11:31" d.capacity),false⟩

def element (id : String) :=
  let i := info "12:39" d.type .lvalue
  Expr.cast i "NoOp" (.unary i "*" false (load "12:40" d.ptr (index d id "12:40" "12:45")))
def atRef (id : String) : Func :=
  ⟨d.atFn,[receiver d,⟨id,.int,false⟩],d.type,ret (element d id),false⟩
def slot (id : String) : Func :=
  ⟨d.slotFn,[receiver d,⟨id,.int,false⟩],d.ptr,ret (index d id "13:30" "13:35"),false⟩

def slotCall (pos arg : String) (e : Expr) := Expr.call (info pos d.ptr .lvalue) d.slotFn
  [.unary (info pos (.ptr d.ty)) "&" false (var pos arg d.ty),e]

def lastIndex (pos endPos : String) := Expr.binary (info pos .int) "-"
  (lit pos d.capacity) (lit endPos 1)

variable (s : Symbols)
def save := Stmt.seq [.decl ⟨s.tmp,d.ptr,false⟩
  (load "19:14" d.ptr (slotCall d "19:14" s.arg (lit "19:21" 0)))]
def first := Expr.binary (info "20:5" d.ptr .lvalue) "="
  (slotCall d "20:5" s.arg (lit "20:12" 0))
  (load "20:17" d.ptr (slotCall d "20:17" s.arg (lastIndex d "20:24" "20:28")))
def last := Expr.binary (info "21:5" d.ptr .lvalue) "="
  (slotCall d "21:5" s.arg (lastIndex d "21:12" "21:16"))
  (load "21:21" d.ptr (var "21:21" s.tmp d.ptr))

def exchange : Func :=
  ⟨d.exchangeFn,[⟨s.arg,d.ty,true⟩],.void,
    .block [save d s,.eval (first d s),.eval (last d s)],false⟩

end Source

structure Matches (p : Program) (d : Template) (s : Symbols) : Prop where
  shape : s.Fresh
  capacity : 2 ≤ d.capacity ∧ d.capacity < 2^31
  record : p.records.find? (·.name == d.cls) = some d.record
  size : p.funcs.find? (·.name == d.sizeFn) = some (Source.size d)
  atRef : p.funcs.find? (·.name == d.atFn) = some (Source.atRef d s.index)
  slot : p.funcs.find? (·.name == d.slotFn) = some (Source.slot d s.offset)
  exchange : p.funcs.find? (·.name == d.exchangeFn) = some (Source.exchange d s)

end Theseus.Library.RefArray
