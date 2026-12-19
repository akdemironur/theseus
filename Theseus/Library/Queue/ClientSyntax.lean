import Theseus.Library.Queue.Contract
import Theseus.Library.Queue.ClientArray

/-! Source constructors for a borrowed queue, result checks and a final
observer. No queue body, record layout or generated program is imported. -/

namespace Theseus.Library.Queue.Client
open Logic

structure Layout where
  data : String
  out : String
  queue : String
  loc : Nat → Nat → String
  outFirst : Bool

/-- The names given by the importer depend on the declaration order. -/
def file (path : String) (outFirst : Bool) : Layout :=
  ⟨"d8", if outFirst then "d9" else "d10", if outFirst then "d10" else "d9",
   fun line col => s!"{path}:{line}:{col}", outFirst⟩

inductive Operation where
  | push (value : Int)
  | pop (check : Option Int)

structure Test where
  op : Operation
  accepted : Bool
  row : Nat
  failure : Nat
  code : Int

inductive Return where
  | size (row : Nat)
  | out (row : Nat)

def lit (pos : String) (x : Int) := Expr.lit ⟨.int,.prvalue,pos⟩ x

namespace Layout
variable (d : Layout)

def dataArg (n row : Nat) :=
  let l := d.loc row 14
  Expr.cast ⟨.ptr .int,.prvalue,l⟩ "ArrayToPointerDecay" (.var ⟨.array .int n,.lvalue,l⟩ d.data)

def array (n : Nat) := Indexed.Automatic.Site.zeros d.data (d.loc 4 17) n

def scalar (row : Nat) (old : Int) :=
  Indexed.Automatic.Site.localInt d.out (d.loc row 13) old

def construct (n row : Nat) : Stmt :=
  .seq [.decl ⟨d.queue,ty,false⟩ (.construct ⟨ty,.prvalue,d.loc row 12⟩ ctorName
    [d.dataArg n row, lit (d.loc row 20) n])]

def declarations (n : Nat) (old : Int) : List Stmt :=
  d.array n :: if d.outFirst then [d.scalar 5 old,d.construct n 6]
                else [d.construct n 5,d.scalar 6 old]

def variableAt (row col : Nat) := Expr.var ⟨.int,.lvalue,d.loc row col⟩ d.out
def read (row col : Nat) :=
  Expr.cast ⟨.int,.prvalue,d.loc row col⟩ "LValueToRValue" (d.variableAt row col)

def receiver (pos : String) (observer : Bool) :=
  let i : Info := ⟨ty,.lvalue,pos⟩
  let q := Expr.var i d.queue
  Expr.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false (if observer then .cast i "NoOp" q else q)

def result : Return → Expr
  | .out row => d.read row 10
  | .size row => .call ⟨.int,.prvalue,d.loc row 10⟩ sizeName [d.receiver (d.loc row 10) true]

def unequal (row col : Nat) (x : Int) :=
  Expr.binary ⟨.bool,.prvalue,d.loc row col⟩ "!=" (d.read row col) (lit (d.loc row (col+7)) x)

end Layout

namespace Test
variable (t : Test)

def col := if t.accepted then 8 else 7
def pos (d : Layout) := d.loc t.row t.col
def info (d : Layout) : Info := ⟨.bool,.prvalue,t.pos d⟩
def start (d : Layout) : Info := ⟨.bool,.prvalue,d.loc t.row 7⟩
def arg (d : Layout) : Expr := match t.op with
  | .push x => lit (d.loc t.row (t.col+11)) x
  | .pop _ => d.variableAt t.row (t.col+10)

def name := match t.op with
  | .push _ => pushName
  | .pop _ => popName

def call (d : Layout) := Expr.call (t.info d) t.name [d.receiver (t.pos d) false, t.arg d]

def mismatch (d : Layout) : Option Expr := match t.op with
  | .pop (some x) => some (d.unequal t.row (t.col+18) x)
  | _ => none

def test (d : Layout) :=
  let failed := if t.accepted then Expr.unary (t.start d) "!" false (t.call d) else t.call d
  match t.mismatch d with
  | some rhs => Expr.binary (t.start d) "||" failed rhs
  | none => failed

def reject (d : Layout) := Stmt.block [.ret (some (lit (d.loc t.row t.failure) t.code))]
def statement (d : Layout) := Stmt.branch (t.test d) (t.reject d) .skip
end Test

def body (d : Layout) (tests : List Test) (ret : Return) :=
  tests.map (fun t => t.statement d) ++ [.ret (some (d.result ret))]

def Entry (p : Program) (d : Layout) (n : Nat) (old : Int) (tests : List Test) (ret : Return) : Prop :=
  initial p = .live [.exec (.block (d.declarations n old ++ body d tests ret)), .endCall "main" .int] [] {}

end Theseus.Library.Queue.Client
