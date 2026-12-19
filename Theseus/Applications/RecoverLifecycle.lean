import Theseus.Applications.RecoverContracts
import Theseus.Framework.Construct
import Theseus.Framework.ScalarFrame

namespace Theseus.Applications.Restoration.Header
open Logic Logic.Guard Framework Iris Iris.BI
local bi (IProp CppGF)

variable (body : Stmt)

section
variable (c : Caller) (n a b v : Int) (u : Bool)

theorem guardDispose :
    Dispose (unit body) dtor (.loc obj) (owed c n a b v u) (destroyed c n a b v u) [event] := by
  let m := destroying (owed c n a b v u) obj guardBlock
  let mid := putInt m x (c.cell v) n
  have store : Exec (unit body) (cleanup body).fn.body m mid := by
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
    (cleanup body) (by cases u <;> rfl) rfl rfl (by exact of_decide_eq_true rfl)
    (by cases u <;> intro k vs <;> rfl) store
    (by cases u <;> rfl)
    (.cons (Dispose.leaf (a := saved) (m := mid.leave)
      (by cases u <;> rfl) (by cases u <;> rfl) (by cases u <;> rfl)) .nil)
    (by cases u <;> rfl)
  have released : (mid.leave.finishDestruction (.loc saved)).finishDestruction (.loc obj) =
      destroyed c n a b v u := by
    cases u <;> rfl'
  rw [← released]
  exact dispose

end

theorem build : Build body := by
  intro γ c n a b k vs
  have live := ctor_owns c n a b
  have run : Exec (unit body) (first body) (entering c n a b).enter (constructed c n a b) := by
    cpp_construct
    all_goals exact of_decide_eq_true rfl
  refine Action.lift (run k vs) ?_
  have frame : Preserves (entering c n a b).enter (constructed c n a b) saved := by
    cpp_preserve
  have issue := fresh_point (γ := γ) live.stored rfl frame
  rw [show addr localLayout.copy = saved from rfl,
      show (localLayout.member n).generation = localLayout.copyGeneration from rfl] at issue
  unfold guardOwn
  iintro ⟨W,X⟩
  imod issue $$ W with ⟨W,S⟩
  imodintro
  iframe
  ipureintro
  exact live

theorem release : Release body := by
  intro γ c n a b v u k vs
  refine Action.lift (guardDispose body c n a b v u k vs) ?_
  have ref : HasInt (owed c n a b v u) x (c.cell v) v := by
    cases u <;> exact ⟨by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  have frame : Preserves (putInt (owed c n a b v u) x (c.cell v) n)
      (destroyed c n a b v u) saved := by
    cases u <;> cpp_preserve
  have retire := end_point (γ := γ) (g := localLayout.copyGeneration) (n := n)
    (restored c n a b v u).2.2 frame
  have restoreRef := write_point (γ := γ) ref n
  rw [show (c.cell v).generation = c.generation from rfl] at restoreRef
  unfold guardOwn
  iintro ⟨W,X,-,S⟩
  imod restoreRef $$ [$W $X] with ⟨W,X⟩
  imod retire $$ [$W $S] with W
  imodintro
  iframe

end Theseus.Applications.Restoration.Header
