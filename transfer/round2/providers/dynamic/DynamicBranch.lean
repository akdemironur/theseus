import DynamicOverwrite
import LagIncoming
import Theseus.Framework.Branches
import Theseus.Framework.GuardedMethod

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method Library.OneField

abbrev input := action.argument
abbrev localBody (m : Memory) (a : Item) (x : Int) :=
  body shape.name (site a).loc (.val input x) m

def stage (m : Memory) (a : Item) (x : Int) : Model → Memory
  | none => Fresh.pushed (padded (localBody (putPtr m a (some x)) a x) 1) x
  | some (j,y) =>
      if y = x then localBody (putPtr m a none) a x
      else localBody (overwrite m j y x) a x

def resultAt (m : Memory) (a : Item) (x : Int) : Model → Memory
  | none => install m a (some x)
  | some (j,y) =>
      if y = x then install m a none
      else padded (overwrite m j y x) 2

def post (m : Memory) (a : Item) (x : Int) := resultAt m a x a.model

variable {p : Program} {m out : Memory} {a : Item} {x : Int} {e : Expr}
    {i j : Info} {yes no : Stmt} {hit : Bool}

theorem choose (tested : Eval p e m (boolean hit) m)
    (next : Exec p (if hit then yes else no) m out) :
    Exec p (.branch e yes no) m out :=
  fun _ _ => (Branch.select tested).trans (next _ _)

theorem braced {xs : List Stmt} (run : Flow p xs m.enter out.enter) :
    Exec p (.block xs) m out :=
  Flow.block run (fun _ _ => Arguments.leave rfl)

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
    (stage m a x a.model).scopes = {} :: scope (.val input x) m.blocks.size :: m.scopes := by
  cases a.model with
  | none =>
    simp [stage,Fresh.pushed,Library.Dynamic.install,padded,localBody,body,frame,Memory.enter,
      putPtr,put,dropped_size,dropped_scopes]
  | some val =>
    obtain ⟨j,y⟩ := val
    rw [stage]
    split
    · simp [localBody,body,frame,Memory.enter,putPtr,put,dropped_size,dropped_scopes]
    · simp [localBody,body,frame,Memory.enter,overwrite,put]

theorem finish (m : Memory) (a : Item) (x : Int) :
    (stage m a x a.model).leave.leave = post m a x := by
  unfold post
  cases a.model with
  | none => exact Fresh.finish
  | some val =>
    obtain ⟨j,y⟩ := val
    rw [stage,resultAt]
    by_cases eq : y = x
    · simp only [if_pos eq]
      exact Library.Method.leave_eq (m := putPtr m a none) (cls := shape.name)
        (a := (site a).loc) (arg := .val input x)
    · simp only [if_neg eq]
      exact Library.Method.leave_eq (m := overwrite m j y x) (cls := shape.name)
        (a := (site a).loc) (arg := .val input x)

theorem Ready.afterCall (h : Ready m a) (x : Int) :
    Update m a (post m a x) {a with model := record.update m.blocks.size a.model x}
      (record.cost a.model x) := by
  unfold post
  cases old : a.model with
  | none => exact h.update (some x)
  | some val =>
    obtain ⟨j,y⟩ := val
    change Update m a (if y = x then install m a none else padded (overwrite m j y x) 2)
      {a with model := if y = x then none else some (j,x)} 2
    by_cases eq : y = x
    · simp only [if_pos eq]
      exact h.update none
    · simp only [if_neg eq]
      exact h.rewritePayload old x

end Transfer.Dynamic
