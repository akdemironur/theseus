import Theseus.Framework.Cleanup
import Theseus.Framework.SelectionMode
import Theseus.Logic.GuardModel

open Theseus Theseus.Logic Theseus.Framework

namespace Theseus.Applications.Restoration
open Logic.Guard

def cleanup := (cpp_select% (destructor (cpp_select% (layout restore "Restore")))).val

variable (c : Caller) (n a b v : Int) (u : Bool)

theorem guardDispose :
    Dispose restore dtor (.loc obj) (owed c n a b v u) (destroyed c n a b v u) [event] := by
  let m := destroying (owed c n a b v u) obj guardBlock
  let mid := putInt m x (c.cell v) n
  have body : Exec restore cleanup.fn.body m mid := by
    have ref : HasInt m.enter x (c.cell v) v := by
      cases u <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    have copy : HasInt m.enter saved (savedBlock n) n := by
      cases u <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
    refine ExecList.braced (mid := mid.enter) (.cons (Exec.discard (Eval.assign
      (Eval.load (Eval.member (v := .loc obj) ?_ ?_) copy)
      (Eval.member (v := .loc obj) ?_ ?_) ref)) .nil) rfl
    all_goals cases u <;> first | rfl |
      exact Eval.dereference (v := .ptr obj) (Eval.cast (Eval.var rfl) (by decide) rfl) rfl
  have dispose := Dispose.explicit (m := owed c n a b v u) (a := obj)
    (before := guardBlock)
    cleanup (by cases u <;> rfl) rfl rfl (by decide)
    (by cases u <;> intro k vs <;> rfl) body
    (by cases u <;> rfl)
    (.cons (Dispose.leaf (a := saved) (m := mid.leave)
      (by cases u <;> rfl) (by cases u <;> rfl) (by cases u <;> rfl)) .nil)
    (by cases u <;> rfl)
  have released : (mid.leave.finishDestruction (.loc saved)).finishDestruction (.loc obj) =
      destroyed c n a b v u := by
    cases u <;> rfl'
  rw [← released]
  exact dispose

/-- The younger scalar can have any declaration ID. It is retired before
the explicitly registered guard. The exception, if present, stays live. -/
def pending (id : String) : Memory :=
  let m := localMem c n a b v (integer v id)
  if u then {m with blocks := m.blocks.push (some (exceptionBlock v))} else m

def younger := (localScope.names.headD ("",Addr.null)).2

theorem release (id : String) :
    Drain restore [("",.loc younger), (dtor,.loc obj)]
      (pending c n a b v u id) (destroyed c n a b v u) [event] := by
  have retire : Dispose restore "" (.loc younger) (pending c n a b v u id) (owed c n a b v u) [] := by
    have done := Dispose.leaf (p := restore) (a := younger) (m := pending c n a b v u id)
      (by cases u <;> rfl) (by cases u <;> rfl) (by cases u <;> rfl)
    cases u <;> exact done
  exact .cons retire (.cons (guardDispose c n a b v u) .nil)

def suspended (n : Int) (u : Bool) : Exit := if u then .raised ex else .ret (.num (n+1))

theorem finish (id : String) (k : Code) (vs : Stack) :
    Segment restore
      (Logic.resume (.leave :: .endCall fn .int :: k) vs (suspended n u) (pending c n a b (n+1) u id))
      (if u then .live (.propagate ex :: k) vs (thrown c n)
       else .live k (.num (n+1) :: vs) (normal c n)) [event] := by
  have exit := (release c n a b (n+1) u id).scope (e := suspended n u)
    (k := .endCall fn .int :: k) (vs := vs) (by cases u <;> rfl)
  refine exit.trans (w := []) ?_
  have last : Drain restore [] (destroyed c n a b (n+1) u).leave
      (destroyed c n a b (n+1) u).leave [] := .nil
  cases u
  · have eq : (destroyed c n a b (n+1) false).leave.leave = normal c n := by rfl'
    rw [← eq]
    exact last.jump rfl rfl
  · have eq : (destroyed c n a b (n+1) true).leave.leave = thrown c n := by rfl'
    rw [← eq]
    exact last.propagate rfl rfl

end Theseus.Applications.Restoration
