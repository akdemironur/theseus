import Theseus.Library.Mini.ClientSyntax
import Theseus.Library.Mini.HistoryAPI

/-! Shared entry and observation language for capacity histories.
This module contains no proof of the current script or its execution. -/
namespace Theseus.Library.Mini.History
open Logic Logic.Indexed Caller

inductive Action where
  | size
  | capacity
  | clear
  | reserve (move : Bool) (amount : Nat) (arg : String)

structure Line where
  id : String
  pos : String
  action : Action

def Line.op (l : Line) : Op := match l.action with
  | .size => .size
  | .capacity => .capacity
  | .clear => .clear
  | .reserve move amount _ => .reserve move amount

def Line.valid (l : Line) : Prop := match l.action with
  | .reserve _ amount _ => Fits amount
  | _ => True

def target (id pos : String) := Expr.var ⟨ty,.lvalue,pos⟩ id

def direct (id pos : String) :=
  Expr.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false (target id pos)

def reader (id pos : String) := Expr.unary ⟨.ptr ty,.prvalue,pos⟩ "&" false
  (.cast ⟨ty,.lvalue,pos⟩ "NoOp" (target id pos))

def Line.call (id : String) (l : Line) : Call :=
  let int := Info.mk .int .prvalue l.pos
  let void := Info.mk .void .prvalue l.pos
  ⟨l.id,match l.action with
    | .size => .call int sizeName [reader id l.pos]
    | .capacity => .call int capacityName [reader id l.pos]
    | .clear => .call void clearName [direct id l.pos]
    | .reserve move amount arg => .call void (if move then reserveMoveName else reserveName)
        [direct id l.pos,.lit ⟨.int,.prvalue,arg⟩ amount]⟩

def request (cap n : Nat) := if n ≤ limit then max cap n else cap
def update (cap : Nat) (line : Line) :=
  match line.action with
  | .reserve _ n _ => request cap n
  | _ => cap

def answer (g : File) (pos : String) := Stmt.ret (some (getter g.vector capacityName pos))

def main (g : File) (a : Input) (lines : List Line) (pos : String) :=
  prologue g a ++ pushes g ++ [save g] ++ commands (lines.map (Line.call g.vector)) ++ [answer g pos]

def Entry (p : Program) (g : File) (a : Input) (lines : List Line) (pos : String) :=
  initial p = .live [.exec (.block (main g a lines pos)),.endCall "main" .int] [] {}

def output (lines : List Line) : Int := Int.ofNat (lines.foldl update 2)
def demand (n : Nat) := 95 + slots 2 n + 2*n

end Theseus.Library.Mini.History
