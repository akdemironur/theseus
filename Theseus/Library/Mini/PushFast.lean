import Theseus.Library.Mini.PushEntry
import Theseus.Library.Mini.Reject
import Theseus.Logic.JoinedCall

/-! Both early errors unwind the reference-argument method without
attempting to charge either operation or destroy the argument. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed Iris Theseus.Library.Dynamic Dynamic.Rollback

variable {m out : Memory} {s : Site} {q : State} {x : Item} {b c : Budget} {p : Program} {i : Info}
  {order : List Nat} {k : Code} {stack vs : Stack} {γ : GName} {start stop : Theseus.State}
  {d : Nat} {code : Int}

theorem deny (h : Ready m s q) (x : Item) (pos lit : String) (code : Int) (ok : Fits code)
    (ss : List Stmt) (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+2 ≤ 2^31) :
    To p (.live (.exec (Source.pushThrow pos lit code) :: (ss.map Instr.exec ++ tail k))
      vs (body m s x))
      (.live (.propagate (Catch.object (m.blocks.size+1)) :: k) vs
        (install (Method.padded m 1) (errorBlock code))) := by
  let ex := Catch.object (m.blocks.size+1)
  let rest := ss.map Instr.exec ++ tail k
  have guard : escapesCleanup ex rest = false := by
    unfold rest
    induction ss with
    | nil => exact safe _
    | cons _ _ ih => exact ih
  have search : nextUnwind ex rest = .cleanup [.leave] (.endCall pushName .void :: k) := by
    clear guard
    unfold rest
    induction ss with
    | nil => rfl
    | cons _ _ ih => exact ih
  have frame : Method.Returning m (body m s x) cls s.loc (arg x) :=
    ⟨rfl,rfl,by simp [body,arg,Method.frame,Memory.enter,Method.Arg.attach]⟩
  have back : Method.restored m (body m s x) = Method.padded m 1 := by
    simp [Method.restored,body,Method.frame,Method.Arg.attach,arg,Memory.enter,
      Array.setIfInBounds,Array.set_push,Method.padded,Object.holes]
  obtain ⟨active,after⟩ := frame.install (errorBlock code)
  have rt : (body m s x).enter.constantFloor = none := (h.body (arg := arg x)).enter.runtime
  refine Arguments.block.trans ?_
  let e := Expr.lit (Source.info lit) code
  refine To.step (u := .live (.eval (.raise (Source.info pos .void) (some e)) ::
    .drop :: .leave :: rest) vs (body m s x).enter) rfl rfl ?_
  refine (throw_int (k := .drop :: .leave :: rest) (int_literal lit ok) rfl rt
    (size (m := m) (s := s) (x := x)) (by omega) guard).trans ?_
  rw [← back,← after]
  exact (Arguments.propagate (rest := rest) rfl rfl).trans (active.unwind search)

theorem excessive (link : Header.Linked library p) (h : Ready m s q)
    (plan : PlanAt m q.plan b) (borrow : Tracked.Members m q.plan x)
    (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs)) (ordinary : Object.Ordinary k)
    (safe : ∀ j, escapesCleanup (Catch.object j) k = false)
    (room : m.blocks.size+2 ≤ 2^31) (huge : q.size = limit) :
    Rule γ p (.live (.invoke i pushName order :: k) stack m) m (usingPlan concrete concretePlan γ s q b)
      k vs (rejected concrete concretePlan γ m s q b 1 73) := by
  have cap := h.layout.legal.limit
  have path := full (i := i) link h borrow hd ordinary (by omega) (by omega)
  rw [huge,beq_self_eq_true] at path
  exact reject_unchanged h plan (path.trans
    (deny h x "114:23" "114:29" 73 (by unfold Fits; decide) Source.pushGrowth safe room))

theorem mismatch (link : Header.Linked library p) :
    Mismatch p concrete concretePlan Tracked.Members := by
  intro γ m s q b src r k vs live valid current borrow ne ordinary safe room i order stack hd
  refine Rule.inspect (usingPlan.read (s := s) (q := q) (m := m) (b := b) live valid) ?_
  rintro ⟨h,plan⟩
  have path := check (i := i) link h borrow current hd ordinary (by omega)
  rw [bne_iff_ne.mpr ne] at path
  exact reject_unchanged h plan (path.trans
    (deny h src "109:25" "109:31" 74 (by unfold Fits; decide)
      (Source.pushFast :: Source.pushSlow) safe room))

/-! In the spare-capacity branch, append runs inside an inner block.
A successful explicit return and the two exceptional cases skip the
remaining growth statements without evaluating them. -/
abbrev branch (m : Memory) (s : Site) (x : Item) := (body m s x).enter
def invoke (m : Memory) (s : Site) (x : Item) (k : Code) (vs : Stack) :=
  Theseus.State.live (.invoke (Source.info "111:7" .void) appendName [0,1] :: fast k)
    (.loc x.loc :: .ptr s.loc :: vs) (branch m s x)

theorem append_call (link : Header.Linked library p) (h : Ready m s q)
    (borrow : Tracked.Members m q.plan x) (hd : gather order stack = ([.ptr s.loc,.loc x.loc],vs))
    (ordinary : Object.Ordinary k) (room : m.blocks.size+1 ≤ 2^31) (space : q.size < q.cap)
    (step : invoke m s x k vs ≠ stop) (path : To p (invoke m s x k vs) stop) :
    To p (.live (.invoke i pushName order :: k) stack m) stop := by
  have begin := enter (i := i) link h borrow hd ordinary room
  rw [decide_eq_true (show (q.size : Int) < q.cap by omega)] at begin
  have current : Ready (branch m s x) s q := h.body.enter
  have here : Inside (branch m s x) s q := ⟨current.vector,(inside (x := x) h).receiver⟩
  refine begin.trans (Arguments.block.trans ?_)
  refine To.step (u := .live (.eval Source.pushAppend :: fast k) vs (branch m s x)) rfl rfl ?_
  exact Segment.call2 path step (Object.addressOf (here.self _) current.layout.vector.direct.address)
    (Eval.var (show (branch m s x).lookup "d26" = .ok (.loc x.loc) by rfl))

theorem abort (h : Ready m s q) (plan : PlanAt m q.plan b)
    (failed : Append.unwind p start (branch m s x) s q c d code (fast k) vs) :
    Rule γ p start m (usingPlan concrete concretePlan γ s q b) k vs
      (rejected concrete concretePlan γ m s q c (d+1) code) := by
  obtain ⟨out,path,step,_,charge⟩ := failed
  let mid : Memory := ⟨out.blocks,(body m s x).scopes⟩
  have restricted : Changes (body m s x) mid d q.plan.owns :=
    ⟨rfl,step.size,step.retired,step.dead,step.shape,step.same⟩
  have no : ¬q.plan.owns m.blocks.size := fun hit => h.outside (.inr hit)
  obtain ⟨frame,change⟩ := Method.Returning.changed restricted rfl no
  have paid : PlanAt (Method.restored m mid) q.plan c :=
    (charge.leaveBlock (m := body m s x) h.body.runtime).restore h.runtime no
  have ready := h.replan paid.layout (fun _ own lt => change.same _ lt (h.layout.external _ own))
  let thrown := install out (errorBlock code)
  have empty : thrown.actions = [] := by
    simp only [thrown,install,Memory.actions,step.scopes,branch,Memory.enter]; rfl
  have leave : thrown.leave = install mid (errorBlock code) := by
    simp only [thrown,install,Memory.leave,step.scopes,branch,Memory.enter]; rfl
  obtain ⟨live,back⟩ := frame.install (errorBlock code)
  have cost : out.blocks.size = m.blocks.size+(d+1) := by
    rw [← change.size]
    simp [Method.restored,mid]
  refine rejected_rule h plan ?_ change ready paid
  rw [← cost,← back]
  refine path.trans ((Arguments.propagate (rest := slow k) rfl empty).trans ?_)
  rw [leave]
  exact live.unwind (fn := pushName) rfl

theorem finish (frame : Method.Returning m out.leave cls s.loc (arg x)) (empty : out.actions = []) :
    To p (.live (fast k) (.unit :: vs) out)
      (.live k (.unit :: vs) (Method.restored m out.leave)) := by
  obtain ⟨a,b,back⟩ := frame.close
  rw [← back]
  refine To.step (u := .live (.exec (.ret none) :: .leave :: slow k) vs out) rfl rfl ?_
  refine To.step rfl rfl ((Arguments.jumpScope empty).trans ?_)
  refine To.step (u := .live (.leave :: .jump .ret :: .endCall pushName .void :: k)
    (.unit :: vs) out.leave) rfl rfl ((To.leave a).trans ?_)
  exact To.step (u := .live (.leave :: k) (.unit :: vs) out.leave.leave) rfl rfl (To.leave b)

theorem returned (h : Ready m s q)
    (run : To p start (.live (fast k) (.unit :: vs) out))
    (step : Added (branch m s x) out 7 (q.touches s) (newItem m x).owns)
    (after : Ready out s (q.push (newItem m x))) (charged : PlanAt out q.plan c) :
    ∃ final, To p start (.live k (.unit :: vs) final) ∧
      Added m final 8 (q.touches s) (newItem m x).owns ∧
      Ready final s (q.push (newItem m x)) ∧ PlanAt final q.plan c := by
  have empty : out.actions = [] := by simp only [Memory.actions,step.scopes,branch,Memory.enter]; rfl
  have leave : out.leave = ⟨out.blocks,(body m s x).scopes⟩ := by
    simp only [Memory.leave,step.scopes,branch,Memory.enter]; rfl
  have restricted : Added (body m s x) out.leave 7 (q.touches s) (newItem m x).owns := by
    rw [leave]
    exact ⟨rfl,step.size,step.dead,step.same,step.holes⟩
  obtain ⟨frame,change⟩ := restricted.restore rfl h.outside
  refine ⟨_,run.trans (finish frame empty),change,?_,?_⟩
  · rw [leave]
    exact (after.leaveBlock (m := body m s x) h.body.runtime).restore h.runtime (by
      rw [State.touches_push]
      exact fun hit => hit.elim h.outside (by simp [newItem,Item.owns]; omega))
  · rw [leave]
    exact (charged.leaveBlock (m := body m s x) h.body.runtime).restore h.runtime
      (fun hit => h.outside (.inr hit))

end Theseus.Library.Mini.Push
