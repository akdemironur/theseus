import Theseus.Framework.Algorithm
import Theseus.Library.Search.Cost
import Theseus.Library.Search.Public

/-! Materialized bounded hit counts. The source profile covers two scalar
kinds, two cursor representations and references for both endpoints.
The callee writes through the first reference, including after a hit.
Only the comparator's scalar key is copied. -/
namespace Theseus.Framework.Algorithm.Count
open Library.Search

/-- Positions belong to the provider. Operations sharing a position
    still have separate paths in the checked syntax tree. -/
structure Sites where
  deref : String
  readField : String
  increment : String
  writeField : String
  selfRef : String
  selfPtr : String
  first : String
  other : String
  initial : String
  test : String
  receiver : String
  stop : String
  compare : String
  cursor : String
  key : String
  bump : String
  counter : String
  advance : String
  advanceArg : String
  result : String
  assignment : Option (String × String) := none

/-- Direct dispatch is a property of each actual key. A name alone
    never supplies a body, layout or successful lookup. -/
structure Provider where
  cls : String
  name : String
  read : String
  inc : String
  neq : String
  sites : Sites
  plain : isVirtual name = false
  plainRead : isVirtual read = false
  plainInc : isVirtual inc = false
  plainNeq : isVirtual neq = false

structure Dict extends Provider where
  kind : Library.Search.Scalar
  mode : Mode
  it : String
  stop : String
  key : String
  hits : String
  field : String
  other : String

namespace Dict
variable (d : Dict)

def elem := d.kind.ty
def ptr := Ty.ptr d.elem
def obj := Ty.record d.cls
def iterator := match d.mode with | .raw => d.ptr | .object => d.obj
def info (pos : String) (ty : Ty) (cat := Cat.prvalue) : Info :=
  ⟨ty,cat,pos⟩
def var (pos : String) (ty : Ty) (id : String) := Expr.var (info pos ty .lvalue) id
def load (pos : String) (ty : Ty) := Expr.cast (info pos ty) "LValueToRValue"

def receiver : Param := ⟨"this",.ptr d.obj,false⟩
def self (pos atPtr : String) := Expr.unary (info pos d.obj .lvalue) "*" false
  (load atPtr (.ptr d.obj) (var atPtr (.ptr d.obj) "this"))
def member (pos : String) (e : Expr) := Expr.member (info pos d.ptr .lvalue) e d.field
def here (pos : String) := load pos d.ptr (d.member pos (d.self pos pos))
def layout : Record := {name := d.cls,fields := [⟨d.field,d.ptr,false⟩]}

def readExpr := Expr.unary (info d.sites.deref d.elem .lvalue) "*" false (d.here d.sites.readField)
def deref : Func :=
  ⟨d.read,[d.receiver],d.elem,.seq [.block [.ret (some d.readExpr)]],false⟩

def target := d.member d.sites.writeField (d.self d.sites.writeField d.sites.writeField)
def advanceExpr := Expr.unary (info d.sites.increment d.ptr .lvalue) "++" false d.target
def selfRef := d.self d.sites.selfRef d.sites.selfPtr
def increment : Func :=
  ⟨d.inc,[d.receiver],d.obj,.seq [.block [.eval d.advanceExpr,.ret (some d.selfRef)]],false⟩

def rhs := load d.sites.other d.ptr (d.member d.sites.other (var d.sites.other d.obj d.other))
def testExpr := Expr.binary (info d.sites.first .bool) "!=" (d.here d.sites.first) d.rhs
def unequal : Func :=
  ⟨d.neq,[d.receiver,⟨d.other,d.obj,true⟩],.bool,.seq [.block [.ret (some d.testExpr)]],false⟩

def thisPtr (pos target : String) :=
  Expr.unary (info pos (.ptr d.obj)) "&" false
    (.cast (info target d.obj .lvalue) "NoOp" (var target d.obj d.it))

def raw (pos id : String) := load pos d.ptr (var pos d.ptr id)
def more := match d.mode with
  | .raw => Expr.binary (info d.sites.test .bool) "!=" (d.raw d.sites.test d.it) (d.raw d.sites.stop d.stop)
  | .object => Expr.call (info d.sites.test .bool) d.neq
      [d.thisPtr d.sites.receiver d.sites.test,var d.sites.stop d.obj d.stop]
def current := match d.mode with
  | .raw => Expr.unary (info d.sites.compare d.elem .lvalue) "*" false (d.raw d.sites.cursor d.it)
  | .object => Expr.call (info d.sites.compare d.elem .lvalue) d.read [d.thisPtr d.sites.compare d.sites.cursor]
def needle := load d.sites.key d.elem (var d.sites.key d.elem d.key)
def compare := Expr.binary (info d.sites.compare .bool) "==" (load d.sites.compare d.elem d.current) d.needle
/-- The key and hits locations are common. An assignment also needs the
    locations of its read and literal. Only an addition of one is accepted. -/
def bump :=
  let localVar := var d.sites.counter .int d.hits
  let atUpdate := info d.sites.bump .int .lvalue
  match d.sites.assignment with
  | none => Expr.unary atUpdate "++" false localVar
  | some (read,one) =>
    Expr.binary atUpdate "=" localVar
      (.binary (info read .int) "+" (load read .int (var read .int d.hits)) (.lit (info one .int) 1))
def stepArg := Expr.unary (info d.sites.advance (.ptr d.obj)) "&" false
  (var d.sites.advanceArg d.obj d.it)
def step := match d.mode with
  | .raw => Expr.unary (info d.sites.advance d.ptr .lvalue) "++" false (var d.sites.advanceArg d.ptr d.it)
  | .object => Expr.call (info d.sites.advance d.obj .lvalue) d.inc [d.stepArg]
def result := load d.sites.result .int (var d.sites.result .int d.hits)
def hit := Stmt.block [.eval d.bump]
def body := Stmt.block [.branch d.compare d.hit .skip,.eval d.step]
def zero := Expr.lit (info d.sites.initial .int) 0
def counter : Param := ⟨d.hits,.int,false⟩
def init := Stmt.seq [.decl d.counter d.zero]
def fn : Func := ⟨d.name,[⟨d.it,d.iterator,true⟩,⟨d.stop,d.iterator,true⟩,⟨d.key,d.elem,false⟩],
  .int,.block [d.init,.loop d.more d.body .skip true,.ret (some d.result)],false⟩

def testHole : Hole := ⟨.more,[1,0],d.more,d.mode.extra 1⟩
def accessHole : Hole := ⟨.current,[1,1,0,0,0,0],d.current,d.mode.extra 1⟩
def compareHole : Hole := ⟨.compare,[1,1,0,0],d.compare,d.mode.extra 1⟩
def updateHole : Hole := ⟨.update,[1,1,0,1,0,0],d.bump,0⟩
def advanceHole : Hole := ⟨.advance,[1,1,1,0],d.step,d.mode.extra 1⟩
def resultHole : Hole := ⟨.observe,[2,0],d.result,0⟩

def schema : Schema :=
  ⟨d.fn,[([0,0],d.counter)],
    match d.mode with | .raw => [] | .object => [d.deref,d.increment,d.unequal],
    match d.mode with | .raw => [] | .object => [d.layout],
    [⟨.initialize,[0,0,0],d.zero,0⟩,d.testHole,d.accessHole,d.compareHole,d.updateHole,
      d.advanceHole,d.resultHole]⟩

/-- One slot for the key and one for the accumulator. Object operations
each use one receiver slot. The final failed guard still invokes !=. -/
def charge (n : Nat) := d.mode.extra (3*n+1)
def slots (n : Nat) := 2 + d.charge n

theorem charge_succ (n : Nat) :
    d.charge (n+1) = d.mode.extra 1 + d.mode.extra 1 + d.mode.extra 1 + d.charge n := by
  unfold charge
  cases d.mode <;> simp only [Mode.extra] <;> omega

theorem direct : isVirtual d.name = false := d.plain

end Dict

structure Accepted (p : Program) (d : Dict) : Prop extends Checked p d.schema where
  free : d.it ≠ "this"
  unshadowed : d.other ≠ "this"

theorem Accepted.link {p q : Program} {d : Dict} (h : Accepted p d)
    (l : Header.Linked p q) : Accepted q d :=
  ⟨h.toChecked.link l,h.free,h.unshadowed⟩

end Theseus.Framework.Algorithm.Count
