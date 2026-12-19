import Theseus.Library.Ring.Ends
import Theseus.Library.Ring.IteratorNamed
import Theseus.Library.Ring.IteratorLeave

/-! The front expression dereferences the begin temporary. The back
expression applies prefix decrement to the end temporary and then
dereferences the returned reference. -/
namespace Theseus.Library.Ring.End
open Logic Logic.Indexed

def dest : End → Destination
  | .front => .first
  | .back => .past false

def tempSite : End → String
  | .front => "599:17"
  | .back => "609:20"

def site : End → String
  | .front => "599:16"
  | .back => "609:16"

def atResult : End → String
  | .front => "599:17"
  | .back => "609:17"

def temp (e : End) : Expr :=
  IteratorResult.temporary e.dest (Source.info e.tempSite (.record iteratorName)).atLoc
    (Source.address e.tempSite)

def lastAddress : Expr :=
  .unary (Source.info "609:18" (.ptr (.record iteratorName))) "&" false End.back.temp

def operand : End → Expr
  | .front => End.front.temp
  | .back => .call (Source.info "609:18" (.record iteratorName) .lvalue)
      Direction.backward.name [lastAddress]

def receiver (e : End) : Expr :=
  .unary (Source.info e.site (.ptr (.record iteratorName))) "&" false
    (.cast (Source.info e.atResult (.record iteratorName) .lvalue) "NoOp" e.operand)

def call (e : End) : Expr :=
  .call (Source.info e.site .int .lvalue) derefName [e.receiver]

def result (e : End) : Expr := .cleanup (Source.info e.site .int .lvalue) e.call

theorem definition {p : Program} (link : Header.Linked library p) (e : End) :
    p.funcs.find? (·.name == e.name) =
      some (Source.observer e.name .int e.result) := by
  cases e <;> exact link.function rfl

def created (e : End) (m : Memory) : IteratorResult := ⟨m.blocks,m.scopes,e.dest⟩

def extra : End → Nat
  | .front => 0
  | .back => 1

theorem cost_eq (e : End) : e.cost = e.dest.cost + (e.extra + 10) + 1 := by cases e <;> rfl

end Theseus.Library.Ring.End
