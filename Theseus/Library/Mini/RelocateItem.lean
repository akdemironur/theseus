import Theseus.Library.Mini.RelocateCharge

/-! Resolve the old vector's plan, construct an actual tracked element
and publish its address. The allocation check and the constructor use
six slots in total. No copy check is made. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

def make (m : Memory) (q : State) (b : Budget) : Tracked.Build := ⟨charged m q b,q.plan,0⟩

variable {p : Program} {m : Memory} {s t : Site} {q u : State} {b : Budget}
  {k : Code} {vs : Stack}

theorem Pair.identity (f : Pair m s q t u b) : (make m q b).x = zero m := by
  simp only [make,Tracked.Build.x,zero,f.paid.2.size]

theorem Pair.allocate (link : Header.Linked library p) (f : Pair m s q t u b)
    (room : m.blocks.size+6 ≤ 2^31) :
    Eval p placeholder (charged m q b).enter (.ptr (zero m).loc) (make m q b).allocated.enter := by
  obtain ⟨paid,step⟩ := f.paid
  have old := f.original.replan paid.layout
    (fun j own lt => step.same j lt (f.original.layout.external j own))
  have ctx : Context (charged m q b) s q := by
    obtain ⟨j,look,nz,free,h⟩ := f.context.bound
    have eq : (charged m q b).lookup "this" = m.lookup "this" := by
      simp only [Memory.lookup,step.scopes]
    exact ⟨j,eq.trans look,nz,free,(step.same _ (Array.getElem?_eq_some_iff.mp h).choose
      (fun pl => free (.inr pl))).trans h⟩
  have arg := Eval.dereference (i := Source.info "133:40" planTy .lvalue)
    ((ctx.enter.inside old.enter.vector).loadPlan "133:41" (p := p))
    paid.enter.layout.direct.designate
  rw [← f.identity]
  refine Tracked.Build.new_value (f := make m q b)
    (s := (Source.info "133:25").atLoc) (t := (Source.info "133:29").atLoc)
    link paid ?_ Eval.lit arg
  rw [f.identity]
  exact room

theorem Pair.before_write (f : Pair m s q t u b) :
    let out := (make m q b).allocated
    Added m out 6 q.plan.owns (zero m).owns ∧
    PlanAt out q.plan (b.spend .allocation) ∧ ItemAt out q.plan (zero m) := by
  obtain ⟨paid,step⟩ := f.paid
  let g := make m q b
  have h : PlanAt g.m g.q (b.spend .allocation) := paid
  have added := g.add q.plan.owns
  have item := Tracked.Build.ready (Tracked.Build.positive h) h.destroyed.runtime
  rw [show g.x = zero m from f.identity] at added item
  exact ⟨(Added.changes (A := (zero m).owns) step).trans added
    (fun _ _ a => a) (fun _ a => a) (fun _ a => a),
    paid.transport (fun _ _ lt => g.earlier _ lt) h.destroyed.runtime,item⟩

theorem Pair.install_one (link : Header.Linked library p) (f : Pair m s q t u b)
    (space : u.size < u.cap) (room : m.blocks.size+6 ≤ 2^31) :
    ∃ out, To p (.live (.exec install :: .exec increase :: k) vs (charged m q b)) (.live k vs out) ∧
      Added m out 6 (u.touches t) (zero m).owns ∧ Ready out t (u.push (zero m)) ∧
      PlanAt out q.plan (b.spend .allocation) := by
  let mid := (make m q b).allocated
  obtain ⟨change,plan,item⟩ := f.before_write
  have name : mid.lookup "d30" = .ok (.loc t.loc) := by
    simp only [Memory.lookup,show mid.scopes = _ from change.scopes]
    exact f.lookup
  have current : Ready mid t u := by
    rw [← f.shared] at plan
    refine f.tmp.replan plan.layout ?_
    intro j own lt
    exact change.same j lt (fun hit => f.tmp.layout.external _ own (f.shared.symm ▸ hit))
  have fresh (j) (hit : (zero m).owns j) : ¬u.touches t j := by
    intro own
    have := f.tmp.present own
    simp only [zero,Item.owns] at hit
    omega
  obtain ⟨out,path,delta,ready,final⟩ := store (p := p) (vs := vs) (k := k)
    current name (f.shared.symm ▸ plan) (f.shared.symm ▸ item) fresh space
    (by change Fits 0;unfold Fits;decide)
  refine ⟨out,begin_install.trans ((f.allocate link room _ _).trans path),?_,ready,f.shared ▸ final⟩
  exact (change.widen (V := u.touches t)
    (fun _ pl => .inr (f.shared.symm ▸ pl))).after delta (fun _ hit => .inl (Append.target space hit))

theorem allocate_one (link : Header.Linked library p) (f : Pair m s q t u b)
    (lt : u.size < q.size) (ok : b.allocations ≠ 0) (ordinary : Object.Ordinary k)
    (room : m.blocks.size+6 ≤ 2^31) :
    ∃ out, To p (.live (.exec allocateBody :: allocAgain :: k) vs m)
        (.live (allocTest ++ k) vs out) ∧
      Added m out 6 (u.touches t) (zero m).owns ∧ Ready out t (u.push (zero m)) ∧
      PlanAt out q.plan (b.spend .allocation) := by
  obtain ⟨mid,run,step,ready,plan⟩ := f.block.install_one (k := .leave :: allocAgain :: k)
    (vs := vs) link (Nat.lt_of_lt_of_le lt f.space) room
  let out : Memory := ⟨mid.blocks,m.scopes⟩
  have empty : mid.actions = [] := by simp only [Memory.actions,step.scopes,Memory.enter];rfl
  have eq : mid.leave = out := by simp only [Memory.leave,step.scopes,Memory.enter];rfl
  refine ⟨out,(f.charge link ok ordinary (by omega)).trans (run.trans ((To.leave empty).trans ?_)),
    ⟨rfl,step.size,step.dead,step.same,step.holes⟩,ready.leaveBlock f.original.runtime,
    plan.leaveBlock f.original.runtime⟩
  rw [eq]
  exact To.step (u := .live (.exec .skip :: (allocTest ++ k)) vs out)
    rfl rfl (Exec.skip _ _)

end Theseus.Library.Mini.Relocate
