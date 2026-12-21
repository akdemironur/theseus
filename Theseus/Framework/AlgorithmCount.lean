import Theseus.Framework.Algorithm
import Theseus.Library.Search.Cost
import Theseus.Library.Search.Public

/-! Materialized bounded hit counts. The source profile covers two scalar
kinds, two cursor representations and references for both endpoints.
The callee writes through the first reference, including after a hit.
Only the comparator's scalar key is copied. -/
namespace Theseus.Framework.Algorithm.Count
open Library.Search

structure Dict where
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
def code := Template.code ⟨d.kind,0⟩
def cls := "bounded::Position<" ++ Template.spelling ⟨d.kind,0⟩ ++ ">"
def obj := Ty.record d.cls
def iterator := match d.mode with | .raw => d.ptr | .object => d.obj
def read := "_ZNK7bounded8PositionI" ++ d.code ++ "EdeEv"
def inc := "_ZN7bounded8PositionI" ++ d.code ++ "EppEv"
def neq := "_ZNK7bounded8PositionI" ++ d.code ++ "EneERKS1_"
def name := "_ZN7bounded9hit_countI" ++ (match d.mode with
  | .raw => "PK" ++ d.code
  | .object => "NS_8PositionI" ++ d.code ++ "EE") ++ d.code ++ "EEiRT_RKS3_T0_"

def info (pos : String) (ty : Ty) (cat := Cat.prvalue) : Info :=
  ⟨ty,cat,"examples/deterministic/count.hpp:" ++ pos⟩
def var (pos : String) (ty : Ty) (id : String) := Expr.var (info pos ty .lvalue) id
def load (pos : String) (ty : Ty) := Expr.cast (info pos ty) "LValueToRValue"

def receiver : Param := ⟨"this",.ptr d.obj,false⟩
def self (pos atPtr : String) := Expr.unary (info pos d.obj .lvalue) "*" false
  (load atPtr (.ptr d.obj) (var atPtr (.ptr d.obj) "this"))
def member (pos : String) (e : Expr) := Expr.member (info pos d.ptr .lvalue) e d.field
def here (pos : String) := load pos d.ptr (d.member pos (d.self pos pos))
def layout : Record := {name := d.cls,fields := [⟨d.field,d.ptr,false⟩]}

def deref : Func :=
  ⟨d.read,[d.receiver],d.elem,.seq [.block [.ret (some
    (.unary (info "8:39" d.elem .lvalue) "*" false (d.here "8:40")))]],false⟩

def increment : Func :=
  ⟨d.inc,[d.receiver],d.obj,.seq [.block [
    .eval (.unary (info "10:5" d.ptr .lvalue) "++" false
      (d.member "10:7" (d.self "10:7" "10:7"))),
    .ret (some (d.self "11:12" "11:13"))]],false⟩

def unequal : Func :=
  ⟨d.neq,[d.receiver,⟨d.other,d.obj,true⟩],.bool,.seq [.block [
    .ret (some (.binary (info "13:55" .bool) "!=" (d.here "13:55")
      (load "13:66" d.ptr (d.member "13:66" (var "13:66" d.obj d.other)))))]],false⟩

def thisPtr (pos target : String) :=
  Expr.unary (info pos (.ptr d.obj)) "&" false
    (.cast (info target d.obj .lvalue) "NoOp" (var target d.obj d.it))

def raw (pos id : String) := load pos d.ptr (var pos d.ptr id)
def more := match d.mode with
  | .raw => Expr.binary (info "21:10" .bool) "!=" (d.raw "21:10" d.it) (d.raw "21:16" d.stop)
  | .object => Expr.call (info "21:10" .bool) d.neq
      [d.thisPtr "21:13" "21:10",var "21:16" d.obj d.stop]
def current := match d.mode with
  | .raw => Expr.unary (info "22:9" d.elem .lvalue) "*" false (d.raw "22:10" d.it)
  | .object => Expr.call (info "22:9" d.elem .lvalue) d.read [d.thisPtr "22:9" "22:10"]
def needle := load "22:16" d.elem (var "22:16" d.elem d.key)
def compare := Expr.binary (info "22:9" .bool) "==" (load "22:9" d.elem d.current) d.needle
def bump := Expr.unary (info "22:21" .int .lvalue) "++" false (var "22:23" .int d.hits)
def step := match d.mode with
  | .raw => Expr.unary (info "23:5" d.ptr .lvalue) "++" false (var "23:7" d.ptr d.it)
  | .object => Expr.call (info "23:5" d.obj .lvalue) d.inc
      [.unary (info "23:5" (.ptr d.obj)) "&" false (var "23:7" d.obj d.it)]
def result := load "25:10" .int (var "25:10" .int d.hits)
def hit := Stmt.block [.eval d.bump]
def body := Stmt.block [.branch d.compare d.hit .skip,.eval d.step]
def zero := Expr.lit (info "20:14" .int) 0
def counter : Param := ⟨d.hits,.int,false⟩
def init := Stmt.seq [.decl d.counter zero]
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
    [⟨.initialize,[0,0,0],zero,0⟩,d.testHole,d.accessHole,d.compareHole,d.updateHole,
      d.advanceHole,d.resultHole]⟩

/-- One slot for the key and one for the accumulator. Object operations
each use one receiver slot. The final failed guard still invokes !=. -/
def charge (n : Nat) := d.mode.extra (3*n+1)
def slots (n : Nat) := 2 + d.charge n

theorem charge_succ (n : Nat) :
    d.charge (n+1) = d.mode.extra 1 + d.mode.extra 1 + d.mode.extra 1 + d.charge n := by
  unfold charge
  cases d.mode <;> simp only [Mode.extra] <;> omega

theorem direct : isVirtual d.name = false := by
  simp only [isVirtual,name,String.toList_append]
  rfl

end Dict

structure Accepted (p : Program) (d : Dict) : Prop extends Checked p d.schema where
  free : d.it ≠ "this"
  unshadowed : d.other ≠ "this"

theorem Accepted.link {p q : Program} {d : Dict} (h : Accepted p d)
    (l : Header.Linked p q) : Accepted q d :=
  ⟨h.toChecked.link l,h.free,h.unshadowed⟩

end Theseus.Framework.Algorithm.Count
