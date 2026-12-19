import Theseus.Library.IntList.Contract

/-! Syntax of a two-list client family. Reuse clears a nonempty then
an empty list before refilling it. A second reverse changes the observed
payload without changing the method specifications. -/
namespace Theseus.Library.IntList.Caller
open Logic

structure File where
  name : String
  a : String
  b : String
  out : String

def source (name : String) : File := ⟨name,"d11","d12","d13"⟩

def File.Distinct (f : File) : Prop := f.a ≠ f.b ∧ f.a ≠ f.out ∧ f.b ≠ f.out

instance (f : File) : Decidable f.Distinct := by unfold File.Distinct; infer_instance

structure Input where
  init : Int
  x : Int
  y : Int
  z : Int
  reuse : Bool
  twice : Bool

def Input.Fits (u : Input) : Prop :=
  Logic.Fits u.init ∧ Logic.Fits u.x ∧ Logic.Fits u.y ∧ Logic.Fits u.z

instance (u : Input) : Decidable u.Fits := by unfold Input.Fits Logic.Fits; infer_instance

def Input.answer (u : Input) := if u.twice then u.z else u.x

def info (t : Ty) (pos : String) (cat := Cat.prvalue) : Info := ⟨t,cat,pos⟩
def lit (pos : String) (x : Int) := Expr.lit (info .int pos) x
def ref (pos name : String) := Expr.var (info .int pos .lvalue) name
def value (pos name : String) := Expr.cast (info .int pos) "LValueToRValue" (ref pos name)
def addr (pos name : String) := Expr.unary (info (.ptr ty) pos) "&" false
  (.var (info ty pos .lvalue) name)
def decl (id pos : String) :=
  Stmt.seq [.decl ⟨id,ty,false⟩ (.construct (info ty pos) ctorName [])]

namespace File
variable (f : File)

def pos (line col : Nat) := s!"{f.name}:{line}:{col}"

def constructor (row : Nat) (id : String) := decl id (f.pos row 11)
def output (x : Int) := Stmt.seq [.decl ⟨f.out,.int,false⟩ (lit (f.pos 6 13) x)]
def push (row : Nat) (id : String) (x : Int) :=
  Stmt.eval (.call (info .void (f.pos row 3)) pushName [addr (f.pos row 3) id,lit (f.pos row 16) x])
def unit (row : Nat) (fn : String) :=
  Stmt.eval (.call (info .void (f.pos row 3)) fn [addr (f.pos row 3) f.a])
def pop (row : Nat) (reply : Expr) :=
  Stmt.branch (.call (info .bool (f.pos row 7)) popName
    [addr (f.pos row 7) f.a,ref (f.pos row 23) f.out]) (.block [.ret (some reply)]) .skip

def reuse (x : Int) (enabled : Bool) : List Stmt :=
  if enabled then [f.unit 10 clearName,f.unit 11 clearName,f.push 12 f.a x] else []
def tail (row : Nat) (z : Int) (twice : Bool) : List Stmt :=
  let endRow := if twice then row+3 else row+2
  [f.push row f.a z,f.unit (row+1) reverseName] ++
    (if twice then [f.unit (row+2) reverseName] else []) ++
    [f.pop endRow (value (f.pos endRow 36) f.out),.ret (some (lit (f.pos (endRow+1) 10) 2))]
def body (u : Input) : List Stmt :=
  [f.constructor 4 f.a,f.constructor 5 f.b,f.output u.init,
    f.pop 7 (lit (f.pos 7 36) 1),f.push 8 f.a u.x,f.push 9 f.b u.y] ++
    f.reuse u.x u.reuse ++ f.tail (if u.reuse then 13 else 10) u.z u.twice

end File

def Entry (p : Program) (f : File) (u : Input) : Prop :=
  initial p = .live [.exec (.block (f.body u)),.endCall "main" .int] [] {}

end Theseus.Library.IntList.Caller
