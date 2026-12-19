import Theseus.Library.Reverse.ClientAccess

/-! Source schema for dynamic_reverse.cpp. Parameters include all literal
locations to allow other clients with different values and offsets. -/

namespace Theseus.Library.Dynamic.Client
open Logic.Indexed.Automatic
open Reverse.Client (atom Position)

structure Layout where
  dataId : String
  answerId : String
  pos : Position
  item : Nat → String

namespace Layout
variable (d : Layout)

def data : Param := ⟨d.dataId,.ptr .int,false⟩
def answer : Param := ⟨d.answerId,.int,false⟩

def init (xs : List Int) := Expr.newObj ⟨.ptr .int,.prvalue,d.pos 4 15⟩
  (some (atom (d.pos 4 23) xs.length))
  (some (.initList ⟨.array .int xs.length,.prvalue,d.pos 4 25⟩ (Site.literals d.item 0 xs)))

def beginArray (xs : List Int) := Stmt.seq [.decl d.data (d.init xs)]

def ptr (line col : Nat) := Expr.cast ⟨.ptr .int,.prvalue,d.pos line col⟩
  "LValueToRValue" (.var ⟨.ptr .int,.lvalue,d.pos line col⟩ d.dataId)

def offset (start : Nat) :=
  Expr.binary ⟨.ptr .int,.prvalue,d.pos 5 11⟩ "+" (d.ptr 5 11) (atom (d.pos 5 18) start)

def callInfo : Info := ⟨.void,.prvalue,d.pos 5 3⟩

def invoke (fn : String) (start n : Nat) :=
  Stmt.eval (.call d.callInfo fn [d.offset start, atom (d.pos 5 21) n])

def read (index : Nat) :=
  Expr.cast ⟨.int,.prvalue,d.pos 6 16⟩ "LValueToRValue"
    (.binary ⟨.int,.lvalue,d.pos 6 16⟩ "[]" (d.ptr 6 16) (atom (d.pos 6 21) index))

def save (index : Nat) := Stmt.seq [.decl d.answer (d.read index)]

def dispose := Stmt.eval (.deleteObj ⟨.void,.prvalue,d.pos 7 3⟩ true (d.ptr 7 12))

def result := Expr.cast ⟨.int,.prvalue,d.pos 8 10⟩ "LValueToRValue"
  (.var ⟨.int,.lvalue,d.pos 8 10⟩ d.answerId)

def statements (fn : String) (xs : List Int) (start n index : Nat) :=
  [d.beginArray xs, d.invoke fn start n, d.save index, d.dispose, .ret (some d.result)]

end Layout

def Entry (p : Program) (d : Layout) (fn : String) (xs : List Int) (start n index : Nat) :=
  initial p = .live [.exec (.block (d.statements fn xs start n index)),.endCall "main" .int] [] {}

end Theseus.Library.Dynamic.Client
