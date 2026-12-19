import Theseus.Control

/-! A syntactic schema for reverse. Declaration names and source positions
are parameters so the proof can be linked into a new translation unit. -/

namespace Theseus.Library.Reverse

structure Source where
  fn : String
  dataId : String
  nId : String
  iId : String
  tmpId : String
  loc : Nat → Nat → String

namespace Source

variable (s : Source)

def info (line col : Nat) (cat : Cat := .prvalue) (ty : Ty := .int) : Info :=
  ⟨ty, cat, s.loc line col⟩

def read (line col : Nat) (id : String) (ty : Ty := .int) : Expr :=
  .cast (s.info line col .prvalue ty) "LValueToRValue" (.var (s.info line col .lvalue ty) id)

def subscript (line col : Nat) (id : String) : Expr :=
  .binary (s.info line col .lvalue) "[]"
    (s.read line col s.dataId (.ptr .int)) (s.read line (col+5) id)

def fetch (line col : Nat) (id : String) : Expr :=
  .cast (s.info line col) "LValueToRValue" (s.subscript line col id)

def init : Stmt := .seq [.decl ⟨s.iId, .int, false⟩ (.lit (s.info 2 11) 0)]

def test : Expr :=
  .binary (s.info 3 10 .prvalue .bool) "<" (s.read 3 10 s.iId)
    (.binary (s.info 3 14) "-" (s.read 3 14 s.nId) (.lit (s.info 3 18) 1))

def decrease : Stmt :=
  .eval (.unary (s.info 4 5 .lvalue) "--" false (.var (s.info 4 7 .lvalue) s.nId))

def save : Stmt := .seq [.decl ⟨s.tmpId, .int, false⟩ (s.fetch 5 15 s.iId)]

def first : Stmt :=
  .eval (.binary (s.info 6 5 .lvalue) "=" (s.subscript 6 5 s.iId) (s.fetch 6 15 s.nId))

def second : Stmt :=
  .eval (.binary (s.info 7 5 .lvalue) "=" (s.subscript 7 5 s.nId) (s.read 7 15 s.tmpId))

def increase : Stmt :=
  .eval (.unary (s.info 8 5 .lvalue) "++" false (.var (s.info 8 7 .lvalue) s.iId))

def body : Stmt := .block [s.decrease, s.save, s.first, s.second, s.increase]
def loop : Stmt := .loop s.test s.body .skip true

def func : Func :=
  ⟨s.fn, [⟨s.dataId, .ptr .int, false⟩, ⟨s.nId, .int, false⟩],
    .void, .block [s.init, s.loop], false⟩

def Matches (p : Program) : Prop := p.funcs.find? (·.name == s.fn) = some s.func

structure Valid : Prop where
  direct : isVirtual s.fn = false
  plain : s.dataId ≠ "this"
  distinct : [s.tmpId, s.iId, s.nId, s.dataId].Nodup
  notMain : s.fn ≠ "main"

end Source
end Theseus.Library.Reverse
