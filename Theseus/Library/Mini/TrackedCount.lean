import Theseus.Library.Mini.PlanCall
import Theseus.Library.Mini.TrackedOwnership
import Theseus.Library.Mini.TrackedSyntax

/-! Run the destructor body on either a local or a dynamic tracked
object. The integer counter saturates at the maximum signed value.
The three plan slots are separate from the object being destroyed. -/
namespace Theseus.Library.Mini.Tracked
open Logic Logic.Indexed

structure Members (m : Memory) (q : Plan) (x : Item) : Prop where
  root : ∃ h, Method.Direct m x.loc h trackedCls ∧ h.fields = (x.header .live).fields
  payload : Slot m x.payload (OneField.member x.root 0 .int (.num x.value)) 0 .int .live (.num x.value)
  plan : Slot m x.plan (OneField.member x.root 8 (.ptr planTy) (.ptr q.loc))
    0 (.ptr planTy) .live (.ptr q.loc)

variable {p : Program} {m out : Memory} {x : Item} {q : Plan} {b : Budget}
  {phase : Phase} {arg : Method.Arg} {k : Code} {vs : Stack} {s : String}

theorem Members.dynamic (h : ItemAt m q x phase) : Members m q x :=
  ⟨⟨_,h.layout.direct,rfl⟩,h.payload,h.plan⟩

theorem Members.transport (h : Members m q x)
    (keep : ∀ j, x.owns j → Kept m out j) (rt : out.constantFloor = none) :
    Members out q x := by
  obtain ⟨hdr,root,fields⟩ := h.root
  refine ⟨⟨_,kept_direct root (keep _ ?_) rt,fields⟩,
    h.payload.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.payload.present).choose) rt,
    h.plan.transport (keep _ ?_ (Array.getElem?_eq_some_iff.mp h.plan.present).choose) rt⟩ <;>
    simp [Item.loc,Item.payload,Item.plan,Item.owns]

theorem Members.in_body (h : Members m q x) :
    Members (Method.body trackedCls x.loc arg m) q x :=
  h.transport (fun _ _ lt => Method.prior lt) (Method.runtime h.plan.runtime)

def Receiver (m : Memory) (x : Item) :=
  ∃ a, m.lookup "this" = .ok (.loc a) ∧ m.load (.loc a) = .ok (.ptr x.loc)

theorem receiver (h : Members m q x) (distinct : arg.distinct) :
    Receiver (Method.body trackedCls x.loc arg m) x := by
  have small := (Array.getElem?_eq_some_iff.mp h.payload.present).choose
  exact Method.receiver distinct (by omega)

theorem Receiver.inner (h : Receiver m x) : Receiver m.enter x := by
  obtain ⟨a,look,read⟩ := h
  exact ⟨a,look,read⟩

theorem Members.self (h : Members m q x) (r : Receiver m x) :
    Eval p (Source.self s trackedTy) m (.loc x.loc) m := by
  obtain ⟨hdr,d,_⟩ := h.root
  obtain ⟨a,n,l⟩ := r
  exact Eval.dereference (Eval.cast (Eval.var n) (by decide) l) d.designate

theorem Members.plan_ptr (h : Members m q x) (r : Receiver m x) :
    Eval p (Source.load s Source.itemPlan trackedTy) m (.ptr q.loc) m := by
  obtain ⟨hdr,d,fields⟩ := h.root
  refine eval_read (Eval.member (h.self r) (d.member (f := ⟨"d6",false,some x.plan,8⟩) ?_ rfl))
    h.plan (by simp)
  rw [fields]; rfl

theorem counter (h : Members m q x) (r : Receiver m x) (a : PlanAt m q b) :
    Eval p (Source.counter s) m (.loc q.destroyed) m :=
  Eval.member (Eval.dereference (h.plan_ptr r) a.layout.direct.designate)
    (a.layout.direct.member (f := ⟨"d2",false,some q.destroyed,8⟩) rfl rfl)

theorem test (h : Members m q x) (r : Receiver m x) (a : PlanAt m q b) :
    Eval p Source.belowMax m (boolean (b.destroyed < 2147483647)) m := by
  have max : Eval p (.lit (Source.info "40:27") 2147483647) m (.num 2147483647) m := Eval.lit
  exact Eval.binary (eval_read (counter h r a) a.destroyed (by simp)) max rfl rfl rfl rfl

def increase (m : Memory) (q : Plan) (b : Budget) :=
  put m q.destroyed (OneField.member q.root 8 .int (.num b.destroyed)) (.num (b.destroyed+1))
def counted (m : Memory) (q : Plan) (b : Budget) :=
  if b.destroyed < 2147483647 then increase m q b else m

theorem record (h : PlanAt m q b) :
    PlanAt (counted m q b) q b.record ∧ Changes m (counted m q b) 0 q.owns := by
  unfold counted Budget.record
  split
  · refine ⟨.build ?_ ?_ ?_ (h.destroyed.after (w := .num (b.destroyed+1)) trivial),
      Changes.write h.destroyed _ (by simp [Plan.destroyed,Plan.owns])⟩
    · exact h.layout.direct.transport (by simp [increase,put,Plan.destroyed,Plan.loc]) h.destroyed.runtime
    · exact h.allocations.transport (by simp [increase,put,Plan.destroyed,Plan.allocations]) h.destroyed.runtime
    · exact h.copies.transport (by simp [increase,put,Plan.destroyed,Plan.copies]) h.destroyed.runtime
  · exact ⟨h,Changes.refl _ _⟩

theorem bump (h : Members m q x) (r : Receiver m x) (a : PlanAt m q b)
    (legal : b.Legal) (ok : b.destroyed < 2147483647) :
    Exec p Source.bump m (increase m q b) := by
  intro k vs
  refine Arguments.block.trans ?_
  have rt : m.enter.constantFloor = none := a.destroyed.runtime
  have addr : Eval p (Source.counter "40:39") m.enter (.loc q.destroyed) m.enter :=
    counter (h.transport (fun _ _ _ => rfl) rt) r.inner (a.transport (fun _ _ _ => rfl) rt)
  have one : Eval p (.lit (Source.info "40:58") 1) m.enter (.num 1) m.enter := Eval.lit
  have slot := a.destroyed.transport (out := m.enter) rfl rt
  have fit := legal.2.2
  have inc := eval_increase (i := Source.info "40:39" .int .lvalue)
    rfl one addr slot (by unfold Fits at *; omega)
  exact (Exec.discard inc _ _).trans (To.leave rfl)

theorem body (h : Members m q x) (a : PlanAt m q b) (legal : b.Legal) :
    Exec p Source.trackedDtor.body (Method.frame trackedCls x.loc .none m)
      (Method.frame trackedCls x.loc .none (counted m q b)) := by
  intro k vs
  let mem := Method.body trackedCls x.loc .none m
  have here : Members mem q x := h.in_body
  have r : Receiver mem x := receiver h trivial
  have plan : PlanAt mem q b :=
    a.transport (fun _ _ lt => Method.prior lt) (Method.runtime a.destroyed.runtime)
  refine Arguments.seq.trans (Arguments.block.trans ((select (test here r plan)).trans ?_))
  by_cases ok : b.destroyed < 2147483647
  · simp only [counted,ok,decide_true,↓reduceIte]
    refine (bump here r plan legal ok _ _).trans ?_
    unfold increase mem
    rw [Method.put_body a.destroyed]
    exact To.leave rfl
  · simp only [counted,ok,decide_false,↓reduceIte]
    exact (Exec.skip _ _).trans (To.leave rfl)

end Theseus.Library.Mini.Tracked
