import Theseus.Library.Mini.PushEntry
import Theseus.Library.Mini.Reject

/-! Both early errors unwind the reference-argument method without
attempting to charge either operation or destroy the argument. -/
namespace Theseus.Library.Mini.Push
open Logic Logic.Indexed Iris Theseus.Library.Dynamic Dynamic.Rollback

variable {m : Memory} {s : Site} {q : State} {x : Item} {b : Budget}
  {p : Program} {i : Info} {order : List Nat} {k : Code} {stack vs : Stack} {γ : GName}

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

end Theseus.Library.Mini.Push
