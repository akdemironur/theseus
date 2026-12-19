import Theseus.Library.Mini.PlanStep
import Theseus.Library.Catch
import Theseus.Logic.Changes

/-! A call to either counter method, parameterized by the caller's
continuation and dispatch. Success uses one retired receiver slot.
Failure also leaves a live exception after the retired receiver. -/
namespace Theseus.Library.Mini
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {q : Plan} {b : Budget} {i : Info}
  {order : List Nat} {stack vs : Stack} {k : Code}

theorem select {yes no : Stmt} {e : Expr} {test : Bool}
    (read : Eval p e m (boolean test) m) :
    To p (.live (.exec (.branch e yes no) :: k) vs m)
      (.live (.exec (if test then yes else no) :: k) vs m) := by
  refine To.step (u := .live (.eval e :: .choose e.info [.exec yes] [.exec no] :: k) vs m)
    rfl rfl ((read _ _).trans ?_)
  cases test
  · exact To.choose (b := false) rfl
  · exact To.choose (b := true) rfl

namespace Charge
open Theseus.Library.Dynamic Dynamic.Rollback Source
variable (c : Charge)

def updated (m : Memory) (q : Plan) (b : Budget) :=
  if 0 < b.left c then c.write m q b else m

theorem update (h : PlanAt m q b) :
    PlanAt (c.updated m q b) q (b.spend c) ∧ Changes m (c.updated m q b) 0 q.owns := by
  unfold updated
  split
  · rename_i pos
    exact ⟨c.written h pos,Changes.write (c.slot h) _ (by cases c <;> simp [Plan.owns,address])⟩
  · rename_i le
    rw [Budget.spend,ite_eq_right le]
    exact ⟨h,Changes.refl _ _⟩

theorem enter (link : Header.Linked library p) (h : PlanAt m q b)
    (hd : gather order stack = ([.ptr q.loc],vs))
    (dispatch : dispatchPhase m (.loc q.loc) k = .loc q.loc)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i c.name order :: k) stack m)
      (.live (.exec (if b.left c == 0 then c.failure else .skip) ::
        .exec c.spend :: .leave :: .endCall c.name .void :: k) vs (localPlan m q)) := by
  have root := h.layout.direct
  refine (Method.enter_checked (arg := .none) (cls := planCls) (code := c.body)
    (barrier := false) (result := .void) (by cases c <;> rfl) (c.definition link)
    dispatch root.runtime space trivial root.mostDerived (root.checkCall (.inl rfl)) root.recordName hd).trans ?_
  exact Arguments.seq.trans (Arguments.block.trans (select (c.zeroTest h)))

theorem exec_spend (h : PlanAt m q b) (ok : b.Legal) :
    Exec p c.spend (localPlan m q) (localPlan (c.updated m q b) q) := by
  intro k vs
  refine (select (c.positiveTest h)).trans ?_
  by_cases positive : 0 < b.left c
  · simp only [updated,positive,decide_true,↓reduceIte]
    exact c.decrement h ok positive _ _
  · simp only [updated,positive,decide_false,↓reduceIte]
    exact Exec.skip _ _

theorem success (link : Header.Linked library p) (h : PlanAt m q b) (ok : b.Legal)
    (available : b.left c ≠ 0) (hd : gather order stack = ([.ptr q.loc],vs))
    (dispatch : dispatchPhase m (.loc q.loc) k = .loc q.loc)
    (space : m.blocks.size + 1 ≤ 2^31) :
    To p (.live (.invoke i c.name order :: k) stack m)
      (.live k (.unit :: vs) (Method.padded (c.updated m q b) 1)) := by
  have start := c.enter (i := i) link h hd dispatch space
  rw [beq_eq_false_iff_ne.mpr available] at start
  refine start.trans ((Exec.skip _ _).trans ((c.exec_spend h ok _ _).trans ?_))
  refine (Arguments.leave rfl).trans ?_
  refine To.step (u := .live (.leave :: k) (.unit :: vs)
    (Method.frame planCls q.loc .none (c.updated m q b))) ?_ rfl ?_
  · cases c <;> rfl
  exact Method.leave

theorem leave_exception {name : String} {d : Addr} {a : Block} :
    (install (Method.frame name d .none m) a).leave = install (Method.padded m 1) a := by
  let tmp := install (install m (Method.self name d)) a
  have pres : tmp.blocks[m.blocks.size]? = some (some (Method.self name d)) := by
    simp [tmp,install,Array.getElem?_push]
  change Method.release tmp m.blocks.size = _
  rw [Method.release_param (t := .ptr (.record name)) (v := .ptr d) pres]
  simp [tmp,install,Method.padded,Object.holes,Array.setIfInBounds,Array.set_push]
  omega

theorem exception (link : Header.Linked library p) (h : PlanAt m q b)
    (zero : b.left c = 0) (hd : gather order stack = ([.ptr q.loc],vs))
    (dispatch : dispatchPhase m (.loc q.loc) k = .loc q.loc)
    (space : m.blocks.size + 2 ≤ 2^31)
    (safe : escapesCleanup (Catch.object (m.blocks.size+1)) k = false) :
    To p (.live (.invoke i c.name order :: k) stack m)
      (.live (.propagate (Catch.object (m.blocks.size+1)) :: k) vs
        (install (Method.padded m 1) (errorBlock c.code))) := by
  have start := c.enter (i := i) link h hd dispatch (by omega)
  rw [zero] at start
  refine start.trans (Arguments.block.trans ?_)
  let mid := (localPlan m q).enter
  let tail := Instr.drop :: .leave :: .exec c.spend :: .leave :: .endCall c.name .void :: k
  let e := Expr.lit (info c.pos.code) c.code
  refine To.step (u := .live (.eval (.raise (info c.pos.raise .void) (some e)) :: tail) vs mid) rfl rfl ?_
  have value : Eval p e mid (.num c.code) mid := by cases c <;> exact Eval.lit
  have size : mid.blocks.size = m.blocks.size+1 := by
    simp [mid,localPlan,Method.body,Memory.enter,Method.frame,Method.Arg.attach]
  have alloc : mid.newException .int (.num c.code) = .ok
      (install mid (errorBlock c.code),.loc ⟨m.blocks.size+1,0⟩) := by
    have room : ¬ 2^31 ≤ mid.blocks.size := by omega
    simp [Memory.newException,Memory.reserve,room,Bind.bind,Except.bind,Pure.pure,Except.pure]
    exact ⟨rfl,by rw [size]⟩
  have rt : mid.constantFloor = none :=
    Method.runtime (cls := planCls) (a := q.loc) (arg := .none) h.layout.direct.runtime
  refine (To.raiseInt (k := tail) value rfl (by simp [Memory.inConstant,rt]) alloc safe).trans ?_
  refine (Arguments.propagate (rest := .exec c.spend :: .leave :: .endCall c.name .void :: k) rfl rfl).trans ?_
  refine (Arguments.propagate (rest := .endCall c.name .void :: k) rfl rfl).trans ?_
  rw [← leave_exception (name := planCls) (d := q.loc)]
  apply Arguments.propagate rfl
  change (install (Method.frame planCls q.loc .none m) (errorBlock c.code)).actions = []
  have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
  simp [Memory.actions,install,Method.frame,Method.scope,empty]

end Charge
end Theseus.Library.Mini
