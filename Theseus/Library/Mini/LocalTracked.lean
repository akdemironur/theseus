import Theseus.Library.Mini.LocalPlan
import Theseus.Library.Mini.TrackedReserve
import Theseus.Library.Mini.TrackedLaunch

/-! Construct a named Tracked value with both allowed argument orders.
The same body serves heap allocation. Only the enclosing scope, storage
class and publication step differ. -/
namespace Theseus.Library.Mini.LocalTracked
open Logic Logic.Indexed
variable {f : Fresh} {p : Program} {r : Plan} {b : Budget} {n : Int}
  {i j l : Info} {k : Code} {vs : Stack}

def next (f : Fresh) (i : Info) (k : Code) : Code :=
  .register trackedDtorName (.loc f.site.loc) ::
    .initLocal i (RecordLocal.binding f.id trackedCls) f.site.loc :: k
def tail (f : Fresh) (i : Info) (k : Code) : Code :=
  .endCall trackedCtorName .void :: .barrier :: .drop :: next f i k
def after (f : Fresh) (r : Plan) (n : Int) : Memory :=
  ⟨Object.holes ((build f r n).blocks ((f.item n).localHeader f.id .live) 2) 2,
    f.trackedScope :: f.rest⟩

theorem launch (link : Header.Linked library p) (plan : PlanAt f.before r b)
    (name : f.before.lookup r.id = .ok (.loc r.loc)) (ne : r.id ≠ f.id)
    (space : f.bs.size+5 ≤ 2^31) (type : i.ty = trackedTy) (int : j.ty = .int)
    (fits : Fits n) :
    To p (.live (.eval (.construct i trackedCtorName [.lit j n,.var l r.id]) ::
        .initLocal i (RecordLocal.binding f.id trackedCls) f.site.loc :: k) vs (f.dest trackedTy))
      (.live (.exec Source.trackedCtor.body :: tail f i k) vs ((build f r n).frame .direct 0)) := by
  have ready := prior n plan
  have nz : f.bs.size ≠ 0 := Tracked.Build.positive ready
  have rt := plan.destroyed.runtime
  have d := (build f r n).direct 0 nz ready.destroyed.runtime
  have read : Eval p (.lit j n) (f.dest trackedTy) (.num n) (f.dest trackedTy) := by
    rw [← LocalPlan.literal_int int fits]
    exact Eval.lit
  have ref : (f.dest trackedTy).lookup r.id = .ok (.loc r.loc) := by
    simpa [Memory.lookup,Fresh.dest,Fresh.before,Fresh.named,List.findSome?_cons,List.lookup,beq_eq_false_iff_ne.mpr ne] using name
  refine Initializer.two read (Eval.var ref) ?_
  intro order args hd
  change constructObject p i trackedCtorName order
    (.initLocal i (RecordLocal.binding f.id trackedCls) f.site.loc :: k)
    args (f.dest trackedTy) false = _
  unfold constructObject
  rw [type]
  unfold trackedTy
  simp only [Source.tracked_def link,hd]
  change checked i (((f.dest trackedTy).beginRecord Source.trackedRecord.fields
    (some trackedTy) p.records none none false (some f.site.loc)).bind
    (fun result => constructorBody p i trackedCtorName Source.trackedRecord
      result.2 [.num n,.loc r.loc] vs (.register trackedDtorName result.2 ::
        .initLocal i (RecordLocal.binding f.id trackedCls) f.site.loc :: k) result.1)) = _
  rw [beginRecord (r := r) (n := n) nz rt space]
  have start : constructorBody p i trackedCtorName Source.trackedRecord
      (.loc f.site.loc) [.num n,.loc r.loc] vs (next f i k) (build f r n).started =
      .ok (.live (.exec Source.trackedCtor.body :: tail f i k) vs ((build f r n).frame .direct 0)) := by
    let g := build f r n
    change (g.started.address (.loc g.x.loc)).bind (fun v =>
      enterFunction p trackedCtorName [v,.num n,.loc r.loc] (.drop :: next f i k) vs g.started) = _
    rw [show g.started.address (.loc g.x.loc) = .ok (.ptr g.x.loc) from d.address]
    exact Tracked.Build.direct_entry_at _ link ready space
  exact congrArg (checked i) start

theorem publish (rt : f.before.constantFloor = none) :
    (build f r n).complete.onExit trackedDtorName (.loc f.site.loc) = after f r n := by
  let g := build f r n
  have present : g.complete.blocks[f.site.loc.block]? = some (some g.building) := by
    simp only [Tracked.Build.complete,Method.padded,Tracked.Build.stage,Object.holes,
      Tracked.Build.blocks,Fresh.site,Site.loc,g,build,Array.getElem?_push,Array.size_push]
    repeat' first | rfl | omega | split
  have scopes : g.complete.scopes = f.named :: f.rest := by
    change g.owned :: f.rest = _
    rw [show g.owned = f.named from owned rt]
  change g.complete.onExit _ _ = _
  simp only [Memory.onExit,Memory.markLive,present,scopes]
  change Memory.mk (g.complete.blocks.setIfInBounds f.bs.size
    (some ((f.item n).localHeader f.id .live))) (f.trackedScope :: f.rest) = _
  simp [Tracked.Build.complete,Method.padded,Tracked.Build.stage,after,Object.holes,
    Tracked.Build.blocks,g,build,Array.setIfInBounds,Array.set_push,Nat.add_assoc]

theorem effect (plan : PlanAt f.before r b) (n : Int) :
    LocalItem (after f r n) r (f.item n) f.id ∧ LocalEffect f (after f r n) f.trackedScope := by
  have rt := plan.destroyed.runtime
  have nz : f.bs.size ≠ 0 := Tracked.Build.positive (prior n plan)
  constructor
  · have d : Method.Direct (after f r n) (f.item n).loc ((f.item n).localHeader f.id .live)
        trackedCls := by
      refine ⟨nz,?_,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩
      simp only [after,Object.holes,Tracked.Build.blocks,build,Fresh.item,Item.loc,
        Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
    refine ⟨d,⟨_,d,rfl⟩,⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
      ⟨Nat.succ_ne_zero _,?_,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩
    all_goals
      simp only [after,Object.holes,Tracked.Build.blocks,build,Fresh.item,Item.payload,Item.plan,
        Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
  · refine ⟨rfl,rt,by simp [after,Object.holes,Tracked.Build.blocks,build],?_,?_,?_⟩
    · simp only [after,Object.holes,Tracked.Build.blocks,build,Array.getElem?_push,Array.size_push]
      rfl
    · intro _
      simp only [after,Object.holes,Tracked.Build.blocks,build,Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split
    · intro j lt
      simp only [after,Object.holes,Tracked.Build.blocks,build,Array.getElem?_push,Array.size_push]
      repeat' first | rfl | omega | split

theorem construct (link : Header.Linked library p) (plan : PlanAt f.before r b)
    (name : f.before.lookup r.id = .ok (.loc r.loc)) (ne : r.id ≠ f.id)
    (space : f.bs.size+5 ≤ 2^31) (i j l : Info) (type : i.ty = trackedTy)
    (int : j.ty = .int) (n : Int) (fits : Fits n) : ∃ out, Exec p (stmt f i j l r n) f.before out ∧
      LocalItem out r (f.item n) f.id ∧ LocalEffect f out f.trackedScope := by
  have facts := effect plan n
  have ready := prior n plan
  have nz : f.bs.size ≠ 0 := Tracked.Build.positive ready
  refine ⟨after f r n,?_,facts⟩
  intro k vs
  let g := build f r n
  refine (RecordLocal.beginCtor (f.reserve_record trackedCls space)).trans ?_
  refine (launch link plan name ne space type int fits).trans ?_
  refine (Tracked.Build.direct_fields ready _ _).trans ?_
  refine To.step (u := .live (.leave :: .barrier :: .drop :: next f i k)
    (.unit :: vs) (g.frame .direct 2)) rfl rfl ?_
  refine (To.leave ?_).trans ?_
  · have empty : ∀ ids, Memory.interleaveExits ids [] = [] := by intro ids; cases ids <;> rfl
    simp [Memory.actions,Tracked.Build.frame,Method.scope,empty]
  have leave : (g.frame .direct 2).leave = g.complete := by
    change (Method.frame trackedCls g.x.loc (.val "d3" g.value) (g.stage 2)).leave = _
    exact Method.leave_eq
  rw [leave]
  refine To.step (u := .live (.drop :: next f i k) (.unit :: vs) g.complete) rfl rfl ?_
  refine To.step (u := .live (next f i k) vs g.complete) rfl rfl ?_
  refine (To.register trackedDtorName (.loc f.site.loc)).trans ?_
  unfold g
  rw [publish plan.destroyed.runtime]
  refine RecordLocal.finish (id := f.id) (cls := trackedCls) ?_
  have root : (after f r n).blocks[f.bs.size]? =
      some (some ((f.item n).localHeader f.id .live)) := facts.1.direct.present
  simp [Memory.phaseAt,show f.site.loc.block = f.bs.size from rfl,nz,root]
  rfl

end Theseus.Library.Mini.LocalTracked
