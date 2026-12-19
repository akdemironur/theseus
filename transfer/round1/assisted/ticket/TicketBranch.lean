import TicketState
import LagIncoming
import Theseus.Framework.Branches
import Theseus.Framework.GuardedMethod

noncomputable section
namespace Transfer.Ticket
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

abbrev input := action.argument
abbrev localBody (m : Memory) (a : Item) (x : Int) :=
  body shape.name (site a).loc (.val input x) m

def beforeEnd (m : Memory) (a : Item) (x : Int) :=
  if x > 0 then Fresh.pushed (padded (localBody (putPtr m a (some x)) a x) 1) x
  else if x = 0 then localBody (putPtr m a none) a x
  else localBody m a x

def post (m : Memory) (a : Item) (x : Int) :=
  if x > 0 then install m a (some x)
  else if x = 0 then install m a none
  else padded m 2

variable {p : Program} {m out : Memory} {a : Item} {x : Int} {e : Expr}
    {i j : Info} {yes no : Stmt} {hit : Bool}

theorem choose (tested : Eval p e m (boolean hit) m)
    (next : Exec p (if hit then yes else no) m out) :
    Exec p (.branch e yes no) m out :=
  fun _ _ => (Branch.select tested).trans (next _ _)

theorem braced {xs : List Stmt} (run : Flow p xs m.enter out.enter) :
    Exec p (.block xs) m out :=
  Flow.block run (fun _ _ => Arguments.leave rfl)

theorem Ready.nz (h : Ready m a) : m.blocks.size ≠ 0 :=
  Nat.ne_of_gt (Array.getElem?_eq_some_iff.mp h.zero).choose

theorem arguments (m : Memory) (a : Item) (x : Int) :
    (localBody m a x).lookup input = .ok (.loc ⟨m.blocks.size+1,0⟩) := by
  simp [localBody,body,frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup]
  rfl

theorem inputSlot (rt : m.constantFloor = none) :
    Slot (localBody m a x) ⟨m.blocks.size+1,0⟩ (param .int (.num x)) 0 .int .live (.num x) :=
  (Fresh.valSlot (input := input) (cls := shape.name) (a := (site a).loc) rt).transport
    rfl (Library.Method.runtime rt)

theorem insideCall (rt : m.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j input)) (localBody m a x).enter (.num x)
      (localBody m a x).enter := by
  have name : (localBody m a x).enter.lookup input = .ok (.loc ⟨m.blocks.size+1,0⟩) :=
    arguments m a x
  have slot := inputSlot (a := a) (x := x) rt
  exact eval_read (Eval.var name) (slot.transport rfl slot.runtime) (by intro eq; cases eq)

theorem before_scopes (m : Memory) (a : Item) (x : Int) :
    (beforeEnd m a x).scopes = {} :: scope (.val input x) m.blocks.size :: m.scopes := by
  unfold beforeEnd
  split
  · simp [Fresh.pushed,Dynamic.install,padded,localBody,body,frame,Memory.enter,putPtr,put,
      dropped_size,dropped_scopes]
  split
  · simp [localBody,body,frame,Memory.enter,putPtr,put,dropped_size,dropped_scopes]
  · rfl

theorem finish (m : Memory) (a : Item) (x : Int) :
    (beforeEnd m a x).leave.leave = post m a x := by
  unfold beforeEnd post
  split
  · exact Fresh.finish
  split
  · exact Library.Method.leave_eq (m := putPtr m a none) (cls := shape.name)
      (a := (site a).loc) (arg := .val input x)
  · exact Library.Method.leave_eq (m := m) (cls := shape.name)
      (a := (site a).loc) (arg := .val input x)

theorem Ready.afterCall (h : Ready m a) (x : Int) :
    Update m a (post m a x) {a with model := exchange.update m.blocks.size a.model x}
      (exchange.cost a.model x) := by
  simp only [post,exchange]
  split
  · exact h.update (some x)
  split
  · exact h.update none
  · exact ⟨rfl,h.steady 2,fun _ mem => .inl mem⟩

end Transfer.Ticket
