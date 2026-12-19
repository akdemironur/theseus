import Theseus.Library.Unique.Readopt

/-! Source positions and declaration names for the independent translation
units. No class definition or executable program is imported here. -/
namespace Theseus.Library.Unique.Caller
open Logic

structure File where
  name : String
  a : String
  b : String
  c : String
  answer : String

def source (name : String) : File := ⟨name,"d6","d7","d8","d9"⟩

def info (t : Ty) (pos : String) (cat := Cat.prvalue) : Info := ⟨t,cat,pos⟩
def lit (pos : String) (x : Int) := Expr.lit (info .int pos) x
def null (pos : String) :=
  Expr.cast (info (.ptr .int) pos) "NullToPointer" (.lit (info (.ptr .void) pos) 0)
def addr (pos id : String) := receiver pos (info ty pos .lvalue) id
def ref (pos name id : String) :=
  Expr.cast (info ty pos .xvalue) "NoOp" (.var (info ty name .lvalue) id)
def observe (pos id : String) :=
  Expr.call (info (.ptr .int) pos) getName [.unary (info (.ptr ty) pos) "&" false
    (.cast (info ty pos .lvalue) "NoOp" (.var (info ty pos .lvalue) id))]
def read (pos call id : String) :=
  Expr.cast (info .int pos) "LValueToRValue"
    (.unary (info .int pos .lvalue) "*" false (observe call id))
def allocate (pos value : String) (x : Int) :=
  Expr.newObj (info (.ptr .int) pos) none (some (lit value x))
def decl (id pos fn : String) (args : List Expr) :=
  Stmt.seq [.decl ⟨id,ty,false⟩ (.construct (info ty pos) fn args)]

namespace File
variable (f : File)
def atPos (line col : Nat) := s!"{f.name}:{line}:{col}"
def make (row col : Nat) (id : String) (x : Int) :=
  decl id (f.atPos row col) adoptName [allocate (f.atPos row (col+2)) (f.atPos row (col+10)) x]
def move (row col : Nat) (dst src : String) :=
  decl dst (f.atPos row col) moveName [ref (f.atPos row (col+2)) (f.atPos row (col+27)) src]
def check (row col : Nat) (id : String) (code : Int) :=
  let pos := f.atPos row col
  Stmt.branch (.binary (info .bool pos) "!=" (observe pos id) (null (f.atPos row (col+11))))
    (.block [.ret (some (lit (f.atPos row (col+27)) code))]) .skip
def assign (row : Nat) (dst src : String) :=
  let pos := f.atPos row 5
  Stmt.eval (.call (info ty pos .lvalue) assignName
    [receiver (f.atPos row 7) (info ty pos .lvalue) dst,ref (f.atPos row 9) (f.atPos row 34) src])
def reset (row : Nat) (id : String) (x : Option Int) :=
  let pos := f.atPos row 5
  let arg := match x with
    | none => null (f.atPos row 13)
    | some n => allocate (f.atPos row 13) (f.atPos row 21) n
  Stmt.eval (.call (info .void pos) resetName [addr pos id,arg])
def take (row : Nat) (dst src : String) :=
  let pos := f.atPos row 17
  decl dst (f.atPos row 15) adoptName [.call (info (.ptr .int) pos) releaseName [addr pos src]]
def bodyA (x : Int) : List Stmt :=
  [f.make 4 13 f.a x,f.move 5 13 f.b f.a,f.check 6 7 f.a 1,
   .ret (some (read (f.atPos 7 10) (f.atPos 7 11) f.b))]
def bodyB (x y z : Int) : List Stmt :=
  [decl f.a (f.atPos 5 15) emptyName [],f.make 6 15 f.b x,
   f.assign 7 f.a f.b,f.check 8 9 f.b 1,f.reset 9 f.b (some y),
   f.assign 10 f.a f.b,f.assign 11 f.a f.a,f.take 12 f.c f.a,
   f.check 13 9 f.a 2,f.reset 14 f.b (some z),f.reset 15 f.b none,
   .eval (.raise (info .void (f.atPos 16 5)) (some (read (f.atPos 16 11) (f.atPos 16 12) f.c)))]
def handler : Handlers :=
  let pos := f.atPos 18 12
  [(some ⟨f.answer,.int,false⟩,.block [.ret (some (.cast (info .int pos) "LValueToRValue"
    (.var (info .int pos .lvalue) f.answer)))])]
end File

def Entry (p : Program) (ss : List Stmt) :=
  initial p = .live [.exec (.block ss),.endCall "main" .int] [] {}

def EntryA (p : Program) (f : File) (x : Int) := Entry p (f.bodyA x)
def EntryB (p : Program) (f : File) (x y z : Int) :=
  Entry p [.attempt (.block (f.bodyB x y z)) f.handler]

end Theseus.Library.Unique.Caller
