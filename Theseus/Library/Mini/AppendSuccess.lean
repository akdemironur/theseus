import Theseus.Library.Mini.AppendAPI
import Theseus.Library.Mini.AppendPublish
import Theseus.Library.Mini.Addition

namespace Theseus.Library.Mini.Append
open Logic Logic.Indexed

variable {m : Memory} {s : Site} {q : State} {src : Item} {b : Budget} {p : Program}
  {i : Info} {order : List Nat} {vs stack : Stack} {k : Code}

theorem identity (plan : PlanAt m q.plan b) :
    (make m s q src b).x = nextItem m src := by
  have eq := (paid (src := src) (s := s) plan).2.size
  rw [size] at eq
  simp [make,Tracked.Build.x,nextItem,eq]

theorem before_write (plan : PlanAt m q.plan b) :
    let out := result m s q src b
    Added (localAt m s src) out 6 q.plan.owns (nextItem m src).owns ∧
    PlanAt out q.plan (nextBudget b) ∧ ItemAt out q.plan (nextItem m src) := by
  let f := make m s q src b
  let g := f.adjusted (b.spend .allocation)
  obtain ⟨atPlan,debit⟩ := paid (s := s) (src := src) plan
  obtain ⟨paidCopy,spent⟩ := Charge.update .copy atPlan
  have ready : PlanAt g.m g.q (nextBudget b) := paidCopy
  have same : g.x = nextItem m src := (f.adjusted_x _).trans (identity plan)
  have change : Changes (localAt m s src) g.m 1 q.plan.owns := debit.trans spent
  have added := g.add q.plan.owns
  have item := Tracked.Build.ready (Tracked.Build.positive ready) ready.destroyed.runtime
  rw [same] at added item
  exact ⟨(Added.changes (A := (nextItem m src).owns) change).trans added
    (fun _ _ a => a) (fun _ a => a) (fun _ a => a),
    ready.transport (fun _ _ lt => g.earlier _ lt) ready.destroyed.runtime,item⟩

theorem fresh (h : Ready m s q) (j) (own : (nextItem m src).owns j) : ¬q.touches s j := by
  intro hit
  have := h.present hit
  simp only [nextItem,Item.owns] at own
  omega

theorem success (link : Header.Linked library p) (h : Ready m s q) (plan : PlanAt m q.plan b)
    (borrow : Tracked.Members m q.plan src) (apart : ∀ j, src.owns j → ¬q.plan.owns j)
    (hd : gather order stack = ([.ptr s.loc,.loc src.loc],vs)) (ordinary : Object.Ordinary k)
    (legal : b.Legal) (ok : b.allocations ≠ 0) (available : b.copies ≠ 0)
    (space : q.size < q.cap) (fits : Fits src.value) (room : m.blocks.size + 7 ≤ 2^31) :
    ∃ out, To p (.live (.invoke i appendName order :: k) stack m) (.live k (.unit :: vs) out) ∧
      Added m out 7 (q.touches s) (nextItem m src).owns ∧
      Ready out s (q.push (nextItem m src)) ∧ PlanAt out q.plan (nextBudget b) := by
  let before := result m s q src b
  have begin := copied (i := i) link h plan borrow apart hd ordinary legal ok available room
  rw [identity plan] at begin
  obtain ⟨changed,charged,item⟩ := before_write (s := s) (src := src) plan
  have current : Ready before s q :=
    (h.body (arg := arg src)).replan charged.layout
      (fun j own lt => changed.same j lt (h.layout.external _ own))
  obtain ⟨t,tab⟩ := spare current space
  have ctx : Context before s q := by
    have lt := (Array.getElem?_eq_some_iff.mp h.layout.vector.direct.present).choose
    have lookup : before.lookup "this" = (localAt m s src).lookup "this" := by
      simp only [Memory.lookup,show before.scopes = _ from changed.scopes]
    refine ⟨m.blocks.size,lookup.trans rfl,by omega,h.outside,?_⟩
    rw [show before.blocks[m.blocks.size]? = _ from changed.same _ (by rw [size];omega)
      (fun own => h.outside (.inr own))]
    simp [localAt,localMem,Method.frame,arg,Method.Arg.attach,Memory.enter]
  obtain ⟨out,run,delta,after,finalPlan⟩ :=
    publish (p := p) (vs := vs) (k := k) current ctx charged item (fresh h) space fits tab
  have addition := (changed.widen (V := q.touches s) (fun _ hit => .inr hit)).after
    delta (fun _ hit => .inl (target space hit))
  obtain ⟨exit,change⟩ := addition.restore rfl h.outside
  have free : ¬(q.push (nextItem m src)).touches s m.blocks.size := by
    rw [State.touches_push]
    exact not_or_intro h.outside (by simp only [nextItem,Item.owns];omega)
  exact ⟨Method.restored m out,begin.trans (run.trans (exit.normal (by decide))),change,
    after.restore h.runtime free,finalPlan.restore h.runtime (fun hit => h.outside (.inr hit))⟩

end Theseus.Library.Mini.Append
