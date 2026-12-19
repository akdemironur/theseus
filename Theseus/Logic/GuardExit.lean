import Theseus.Logic.GuardBorrow

namespace Theseus.Logic.Guard

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

def suffix (k : Code) : Code := .exec statements[3]! :: continuation k
def throwInfo := site "14:16" .void .prvalue
def operand := Expr.cast (site "14:22" .int .prvalue) "LValueToRValue"
  (.cast (site "14:22" .int .xvalue) "NoOp" (.var (site "14:22") "d8"))
def pending (k : Code) : Code := .drop :: .leave :: suffix k

def raised (c : Caller) (n a b : Int) : Memory :=
  let m := (ready c n a b).enter
  {m with blocks := m.blocks.push (some (exceptionBlock (n+1)))}

/-- Scalar throw is only permitted to begin propagation when there
is no earlier suspended exception before the next handler or barrier. -/
theorem throw_value (c : Caller) (n a b : Int) (k : Code) (vs : Stack)
    (noEsc : escapesCleanup ex k = false) :
    To restore (.live (.eval (.raise throwInfo (some operand)) :: pending k)
        vs (ready c n a b).enter)
      (.live (.propagate ex :: pending k) vs (raised c n a b)) := by
  have y_live : HasInt (ready c n a b).enter (addr 9) (integer (n+1) y.id) (n+1) :=
    ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have read : Eval restore operand (ready c n a b).enter (.num (n+1)) (ready c n a b).enter :=
    Eval.load (Eval.cast (v := .loc (addr 9)) (Eval.var rfl) (by decide) rfl) y_live
  exact To.raiseInt (v := ex.loc) read rfl rfl rfl noEsc

def cleanup (k : Code) (unwind : Bool) : Code :=
  .expire :: (if unwind then .propagate ex else .jump .ret) :: .endCall fn .int :: k

def resultStack (n : Int) (vs : Stack) (unwind : Bool) : Stack :=
  if unwind then vs else .num (n+1) :: vs

def launch (c : Caller) (n a b : Int) (k : Code) (vs : Stack) (unwind : Bool) : State :=
  .live (.destroy dtor (.loc obj) :: cleanup k unwind) (resultStack n vs unwind)
    (owed c n a b (n+1) unwind)

/-- On a return, unwinding retires the younger y before Restore. -/
theorem return_cleanup (c : Caller) (n a b : Int) (k : Code) (vs : Stack) :
    To restore (.live (choose :: suffix k) (boolean false :: vs) (ready c n a b))
      (launch c n a b k vs false) := by
  guard_block

/-- On a throw, unwinding retires y, preserving the new exception object. -/
theorem throw_cleanup (c : Caller) (n a b : Int) (k : Code) (vs : Stack)
    (noEsc : escapesCleanup ex k = false) :
    To restore (.live (choose :: suffix k) (boolean true :: vs) (ready c n a b))
      (launch c n a b k vs true) := by
  refine Segment.trans (v := []) (w := []) ?_ ((throw_value c n a b k vs noEsc).trans ?_)
  · guard_block
  · guard_block

def resumeAt (c : Caller) (n : Int) (k : Code) (vs : Stack) (unwind : Bool) : State :=
  if unwind then .live (.propagate ex :: k) vs (thrown c n)
  else .live k (.num (n+1) :: vs) (normal c n)

theorem leave_attempt (c : Caller) (n a b : Int) (k : Code) (vs : Stack) (unwind : Bool) :
    To restore
      (.live (cleanup k unwind) (resultStack n vs unwind) (destroyed c n a b (n+1) unwind))
      (resumeAt c n k vs unwind) := by
  cases unwind <;> guard_block

/-- The destructor contract discharges the action before exit of the
function's parameter scope. The only observation is actual entry. -/
theorem discharge (destroy : Destructor) (c : Caller) (n a b : Int)
    (k : Code) (vs : Stack) (unwind : Bool) :
    Segment restore (launch c n a b k vs unwind)
      (resumeAt c n k vs unwind) [event] := by
  have call := (destroy c n a b (n+1) unwind (cleanup k unwind)
    (resultStack n vs unwind) (dtor_ready ..).1).1
  exact call.trans (leave_attempt c n a b k vs unwind)

end Theseus.Logic.Guard
