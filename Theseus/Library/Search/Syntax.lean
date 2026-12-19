import Theseus.Library.Search.Public

/-! A single pair of algorithm bodies and four iterator operators,
parameterized by the template arguments and local declaration names.
The library proof will use these body shapes without enumerating the
chosen specializations. -/
namespace Theseus.Library.Search

structure Names where
  values : String
  range : String
  it : String
  stop : String

structure Names.Fresh (n : Names) : Prop where
  distinct : [n.values,n.range,n.it,n.stop].Nodup
  free : n.values ≠ "this"

structure Symbols where
  equal : String
  unequal : String
  locals : Mode → Names

structure Symbols.Fresh (s : Symbols) : Prop where
  equal : s.equal ≠ "this"
  unequal : s.unequal ≠ "this"
  locals : ∀ mode, (s.locals mode).Fresh

namespace Source
variable (d : Template)

def info (pos : String) (t : Ty) (cat := Cat.prvalue) : Info :=
  ⟨t,cat,"examples/library/search.hpp:" ++ pos⟩

def var (pos id : String) (t : Ty) := Expr.var (info pos t .lvalue) id
def load (pos : String) (t : Ty) (e : Expr) := Expr.cast (info pos t) "LValueToRValue" e
def field (pos : String) (t : Ty) (e : Expr) (id : String) :=
  Expr.member (info pos t .lvalue) e id

def rangeRecord : Record :=
  {name := d.rangeName,fields := [⟨d.firstField,.uint,false⟩,
    ⟨d.lastField,.uint,false⟩,⟨d.keyField,d.elem,false⟩]}

def cursorRecord : Record :=
  {name := d.cls,fields := [⟨d.posField,d.ptr,false⟩]}

def receiver : Param := ⟨"this",.ptr d.cursorTy,false⟩

def self (pos ptr : String) :=
  Expr.unary (info pos d.cursorTy .lvalue) "*" false
    (load ptr (.ptr d.cursorTy) (var ptr "this" (.ptr d.cursorTy)))

def address (pos : String) (e : Expr) := Expr.unary (info pos (.ptr d.cursorTy)) "&" false e
def posField (pos : String) (e : Expr) := field pos d.ptr e d.posField
def posRead (pos : String) (e : Expr) := load pos d.ptr (posField d pos e)
def ret (e : Expr) := Stmt.ret (some e)

def derefExpr := Expr.unary (info "19:42" d.elem .lvalue) "*" false
  (posRead d "19:43" (self d "19:43" "19:43"))

def deref : Func :=
  ⟨d.opRead,[receiver d],d.elem,.seq [.block [ret (derefExpr d)]],false⟩

def incrementExpr := Expr.unary (info "20:26" d.ptr .lvalue) "++" false
  (posField d "20:28" (self d "20:28" "20:28"))

def increment : Func :=
  ⟨d.opInc,[receiver d],d.cursorTy,.seq [.block [.eval (incrementExpr d),
    ret (self d "20:40" "20:41")]],false⟩

def equalExpr (id : String) := Expr.binary (info "22:16" .bool) "=="
  (posRead d "22:16" (self d "22:16" "22:16"))
  (posRead d "22:23" (var "22:23" id d.cursorTy))

def equal (id : String) : Func :=
  ⟨d.opEq,[receiver d,⟨id,d.cursorTy,true⟩],.bool,
    .seq [.block [ret (equalExpr d id)]],false⟩

def unequalExpr (id : String) := Expr.unary (info "24:55" .bool) "!" false
  (.call (info "24:57" .bool) d.opEq
    [address d "24:63" (self d "24:57" "24:58"),var "24:66" id d.cursorTy])

def unequal (id : String) : Func :=
  ⟨d.opNe,[receiver d,⟨id,d.cursorTy,true⟩],.bool,
    .seq [.block [ret (unequalExpr d id)]],false⟩

variable (n : Names)

def decay (pos : String) := Expr.cast (info pos d.ptr) "ArrayToPointerDecay" (var pos n.values d.array)

def readField (pos : String) (t : Ty) (id : String) :=
  load pos t (field pos t (var pos n.range d.rangeTy) id)

def endpoint (pos other : String) (id : String) :=
  Expr.cast (info pos d.ptr) "NoOp" (.binary (info pos d.ptr) "+"
    (decay d n pos) (readField d n other .uint id))

def declare (id : String) (t : Ty) (e : Expr) := Stmt.seq [.decl ⟨id,t,false⟩ e]

def init : Mode → Stmt
  | .raw => declare n.it d.ptr (endpoint d n "37:19" "37:28" d.firstField)
  | .object => declare n.it d.cursorTy (.aggregate (info "29:20" d.cursorTy)
      .braces [endpoint d n "29:21" "29:30" d.firstField])

def finish : Mode → Stmt
  | .raw => declare n.stop d.ptr (endpoint d n "38:20" "38:29" d.lastField)
  | .object => declare n.stop d.cursorTy (.aggregate (info "30:21" d.cursorTy)
      .braces [endpoint d n "30:22" "30:31" d.lastField])

def raw (pos id : String) := load pos d.ptr (var pos id d.ptr)
def asConst (pos id : String) := Expr.cast (info pos d.cursorTy .lvalue) "NoOp" (var pos id d.cursorTy)

def more : Mode → Expr
  | .raw => .binary (info "39:12" .bool) "!=" (raw d "39:12" n.it) (raw d "39:18" n.stop)
  | .object => .call (info "31:12" .bool) d.opNe
      [address d "31:15" (asConst d "31:12" n.it), asConst d "31:18" n.stop]

def current : Mode → Expr
  | .raw => .unary (info "39:25" d.elem .lvalue) "*" false (raw d "39:26" n.it)
  | .object => .call (info "31:25" d.elem .lvalue) d.opRead
      [address d "31:25" (asConst d "31:26" n.it)]

def line : Mode → String
  | .raw => "39:"
  | .object => "31:"

def mismatch (mode : Mode) :=
  let pos := line mode ++ "25"
  Expr.binary (info pos .bool) "!=" (load pos d.elem (current d n mode))
    (readField d n (line mode ++ "32") d.elem d.keyField)

def test (mode : Mode) := Expr.binary (info (line mode ++ "12") .bool) "&&"
  (more d n mode) (mismatch d n mode)

def step : Mode → Expr
  | .raw => .unary (info "39:39" d.ptr .lvalue) "++" false (var "39:41" n.it d.ptr)
  | .object => .call (info "31:39" d.cursorTy .lvalue) d.opInc
      [address d "31:39" (var "31:41" n.it d.cursorTy)]

def loopBody (mode : Mode) := Stmt.block [.eval (step d n mode)]

def resultExpr (mode : Mode) :=
  let (castPos,pos,base) := match mode with
    | .raw => ("40:12","40:21","40:26")
    | .object => ("32:12","32:21","32:30")
  let e := match mode with
    | .raw => raw d pos n.it
    | .object => posRead d pos (var pos n.it d.cursorTy)
  Expr.cast (info castPos .uint) "NoOp" (.cast (info pos .uint) "IntegralCast"
    (.binary (info pos .long) "-" e (decay d n base)))

def algorithm (mode : Mode) : Func :=
  ⟨d.fn mode,[⟨n.values,d.array,true⟩,⟨n.range,d.rangeTy,true⟩],.uint,
    .block [init d n mode,finish d n mode,
      .loop (test d n mode) (loopBody d n mode) .skip true,ret (resultExpr d n mode)],false⟩

end Source

open Source

structure Matches (p : Program) (d : Template) (s : Symbols) : Prop where
  shape : s.Fresh
  range : p.records.find? (·.name == d.rangeName) = some (rangeRecord d)
  cursor : p.records.find? (·.name == d.cls) = some (cursorRecord d)
  read : p.funcs.find? (·.name == d.opRead) = some (deref d)
  inc : p.funcs.find? (·.name == d.opInc) = some (increment d)
  eq : p.funcs.find? (·.name == d.opEq) = some (equal d s.equal)
  ne : p.funcs.find? (·.name == d.opNe) = some (unequal d s.unequal)
  search : ∀ mode, p.funcs.find? (·.name == d.fn mode) =
    some (algorithm d (s.locals mode) mode)

end Theseus.Library.Search
