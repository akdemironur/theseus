import DynamicPatch
import Theseus.Framework.Branches
import Theseus.Framework.GuardedMethod

noncomputable section
namespace Transfer.Dynamic
open Theseus Logic Logic.Indexed Framework Framework.Automatic Library Library.Method

abbrev localBody (m : Memory) (a : Item) (x : Int) :=
  body shape.name (loc a.root) (.val argName x) m

def beforeEnd (m : Memory) (a : Item) (x : Int) :=
  if x > 49 then Fresh.pushed (padded (localBody (writeNew m a .hi) a x) 1) x
  else if x > 0 then Fresh.pushed (padded (localBody (writeNew m a .lo) a x) 1) x
  else localBody m a x

def post (m : Memory) (a : Item) (x : Int) :=
  if x > 49 then advance m a .hi x
  else if x > 0 then advance m a .lo x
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

theorem arguments (m : Memory) (a : Item) (x : Int) :
    (localBody m a x).lookup argName = .ok (.loc ⟨m.blocks.size+1,0⟩) := by
  simp [localBody,body,frame,scope,Arg.names,Memory.enter,Memory.lookup,List.findSome?,List.lookup]
  rfl

theorem inputSlot (rt : m.constantFloor = none) :
    Slot (localBody m a x) ⟨m.blocks.size+1,0⟩ (param .int (.num x)) 0 .int .live (.num x) :=
  (Fresh.valSlot (input := argName) (cls := shape.name) (a := loc a.root) rt).transport
    rfl (Library.Method.runtime rt)

theorem innerSlot (rt : m.constantFloor = none) :
    Slot (localBody m a x).enter ⟨m.blocks.size+1,0⟩ (param .int (.num x)) 0 .int .live (.num x) :=
  (inputSlot (a := a) (x := x) rt).transport rfl (inputSlot (a := a) (x := x) rt).runtime

theorem insideCall (rt : m.constantFloor = none) :
    Eval p (.cast i "LValueToRValue" (.var j argName)) (localBody m a x).enter (.num x)
      (localBody m a x).enter := by
  have name : (localBody m a x).enter.lookup argName = .ok (.loc ⟨m.blocks.size+1,0⟩) :=
    arguments m a x
  exact eval_read (Eval.var name) (innerSlot rt) (by intro eq; cases eq)

theorem localSize (m : Memory) (a : Item) (x : Int) :
    (localBody m a x).blocks.size = m.blocks.size + 2 := by
  simp [Memory.enter,MemberSlot.frameSize,Arg.cost]

theorem before_scopes (m : Memory) (a : Item) (x : Int) :
    (beforeEnd m a x).scopes = {} :: scope (.val argName x) m.blocks.size :: m.scopes := by
  unfold beforeEnd
  split
  · simp [Fresh.pushed,Library.Dynamic.install,padded,localBody,body,frame,Memory.enter,
      writeNew,put,released,dropped_size,dropped_scopes]
  split
  · simp [Fresh.pushed,Library.Dynamic.install,padded,localBody,body,frame,Memory.enter,
      writeNew,put,released,dropped_size,dropped_scopes]
  · rfl

theorem finish (m : Memory) (a : Item) (x : Int) :
    (beforeEnd m a x).leave.leave = post m a x := by
  unfold beforeEnd post
  split
  · exact Fresh.finish
  split
  · exact Fresh.finish
  · exact Library.Method.leave_eq (m := m) (cls := shape.name)
      (a := loc a.root) (arg := .val argName x)

theorem Live.afterCall (h : Live m a) (fit : Fits x) :
    Update m a (post m a x) {a with model := mark.update m.blocks.size a.model x}
      (mark.cost a.model x) := by
  simp only [post,mark]
  by_cases high : x > 49
  · have pos : x > 0 := by omega
    simp only [ite_eq_left high,ite_eq_left pos]
    exact h.edited (b := .hi) fit high
  simp only [ite_eq_right high]
  by_cases pos : x > 0
  · simp only [ite_eq_left pos]
    exact h.edited (b := .lo) fit ⟨pos,by omega⟩
  simp only [ite_eq_right pos]
  exact ⟨rfl,paddedPatch h 2,fun _ mem => .inl mem⟩

end Transfer.Dynamic
