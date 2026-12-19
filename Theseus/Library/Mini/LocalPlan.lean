import Theseus.Library.Mini.PlanReserve

/-! Local plan creation, including the nonthrowing call barrier and
registration of the implicit destructor after the receiver leaves. -/
namespace Theseus.Library.Mini.LocalPlan
open Logic Logic.Indexed Source
variable {f : Fresh} {p : Program} {i : Info} {k : Code} {vs : Stack}

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register "" (.loc f.site.loc) :: .initLocal i (RecordLocal.binding f.id planCls) f.site.loc :: k

def tail (f : Fresh) (i : Info) (k : Code) : Code :=
  .endCall planCtorName .void :: .barrier :: .drop :: next f i k

theorem launch (link : Header.Linked library p) (nz : f.bs.size ≠ 0)
    (rt : f.before.constantFloor = none) (space : f.bs.size+5 ≤ 2^31) (type : i.ty = planTy) :
    To p (.live (.construct i planCtorName [] ::
        .initLocal i (RecordLocal.binding f.id planCls) f.site.loc :: k) vs (f.dest planTy))
      (.live (.exec planCtor.body :: tail f i k) vs (frame f 0)) := by
  have d := root 0 nz rt
  have start : constructorBody p i planCtorName planRecord (.loc f.site.loc) []
      vs (next f i k) (stage f 0) =
      .ok (.live (.exec planCtor.body :: tail f i k) vs (frame f 0)) := by
    change ((stage f 0).address (.loc f.site.loc)).bind (fun v =>
      enterFunction p planCtorName [v] (.drop :: next f i k) vs (stage f 0)) = _
    rw [d.address]
    refine Method.enterFunction_eq (setup := []) (m := stage f 0) (cls := planCls)
      (a := f.site.loc) (fn := planCtorName) (arg := .none) (code := planCtor.body)
      (result := .void) (k := .drop :: next f i k) (barrier := true)
      (planCtor_def link) d.runtime ?_ trivial d.recordName
    simpa [stage,blocks,Method.Arg.cost,Nat.add_assoc] using space
  refine Segment.one ?_ rfl
  change [constructObject p i planCtorName [] (.initLocal i (RecordLocal.binding f.id planCls)
    f.site.loc :: k) vs (f.dest planTy) false] = _
  unfold constructObject
  rw [type]
  unfold planTy
  simp only [plan_def link]
  change [checked i (((f.dest planTy).beginRecord planRecord.fields (some planTy) p.records
    none none false (some f.site.loc)).bind (fun result => constructorBody p i planCtorName
      planRecord result.2 [] vs (.register "" result.2 ::
        .initLocal i (RecordLocal.binding f.id planCls) f.site.loc :: k) result.1))] = _
  rw [beginRecord nz space]
  exact congrArg (fun r => [checked i r]) start

theorem publish (f : Fresh) :
    (Method.padded (stage f 3) 1).onExit "" (.loc f.site.loc) = after f := by
  have present : (Method.padded (stage f 3) 1).blocks[f.site.loc.block]? =
      some (some (f.plan.header .constructing)) := by
    simp only [Method.padded,Object.holes,stage,blocks,Fresh.site,Site.loc,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  simp only [Memory.onExit,Memory.markLive,present,
    show (Method.padded (stage f 3) 1).scopes = f.named :: f.rest from rfl]
  change Memory.mk ((Method.padded (stage f 3) 1).blocks.setIfInBounds f.bs.size
    (some (f.plan.header .live))) (f.planScope :: f.rest) = _
  simp [Method.padded,Object.holes,stage,blocks,after,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem effect (nz : f.bs.size ≠ 0) (rt : f.before.constantFloor = none) :
    PlanAt (after f) f.plan Budget.initial ∧ LocalEffect f (after f) f.planScope := by
  constructor
  · refine PlanAt.build ⟨nz,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩
      ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
      ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
      ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩
    all_goals
      simp only [after,blocks,Fresh.plan,Plan.loc,Plan.allocations,Plan.copies,Plan.destroyed,
        Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
  · refine ⟨rfl,rt,by simp [after,blocks],?_,?_,?_⟩
    · simp only [after,blocks,Array.getElem?_push,Array.size_push]
      rfl
    · intro bad
      have same := congrArg (fun s => s.exits.head?.map Prod.fst) bad
      exact absurd (show "" = trackedDtorName from Option.some.inj same) (by decide)
    · intro j lt
      simp only [after,blocks,Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split

theorem construct (link : Header.Linked library p) (nz : f.bs.size ≠ 0)
    (rt : f.before.constantFloor = none) (space : f.bs.size+5 ≤ 2^31) (i : Info)
    (type : i.ty = planTy) : ∃ out, Exec p (stmt f i) f.before out ∧
      PlanAt out f.plan Budget.initial ∧ LocalEffect f out f.planScope := by
  have facts := effect nz rt
  refine ⟨after f,?_,facts⟩
  intro k vs
  refine (RecordLocal.beginCtor (f.reserve_record planCls space)).trans ?_
  refine (RecordLocal.noArgs (by simp [ctorCode,planCtorName])).trans ?_
  refine (launch link nz rt space type).trans ((body nz rt _ _).trans ?_)
  refine To.step (u := .live (.leave :: .barrier :: .drop :: next f i k)
    (.unit :: vs) (frame f 3)) rfl rfl ?_
  refine Method.leave.trans ?_
  refine To.step (u := .live (.drop :: next f i k) (.unit :: vs)
    (Method.padded (stage f 3) 1)) rfl rfl ?_
  refine To.step (u := .live (next f i k) vs (Method.padded (stage f 3) 1)) rfl rfl ?_
  refine (To.register "" (.loc f.site.loc)).trans ?_
  rw [publish]
  refine RecordLocal.finish (id := f.id) (cls := planCls) ?_
  have root : (after f).blocks[f.bs.size]? = some (some (f.plan.header .live)) :=
    facts.1.layout.direct.present
  simp [Memory.phaseAt,show f.site.loc.block = f.bs.size from rfl,nz,root]
  rfl

end Theseus.Library.Mini.LocalPlan
