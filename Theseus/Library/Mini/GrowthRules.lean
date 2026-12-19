import Theseus.Library.Mini.GrowthAPI
import Theseus.Library.Mini.GrowthPublish
import Theseus.Library.Mini.GrowthAbort
import Theseus.Library.Mini.Exchange

/-! A successful table allocation publishes the new vector and empty
slot array. A refused charge returns the original plan and the actual
live integer exception to the caller. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {g : Growth} {m : Memory} {b : Budget} {γ : GName}

theorem issue (plan : PlanAt g.f.before g.r b) (built : g.Created m)
    (h : Ready m g.f.site g.state) (next : PlanAt m g.r (b.spend .allocation)) :
    heap γ g.f.before ∗ budget γ g.r b ⊢ |==>
      (heap γ m ∗ usingPlan concrete concretePlan γ g.f.site g.state (b.spend .allocation)) := by
  have unique : ((resources g.f.site g.state ++ planBatch g.r (b.spend .allocation)).map
      Prod.fst).Nodup := by
    rw [List.map_append,List.nodup_append]
    refine ⟨resources.unique h.layout,planBatch.unique _ _,?_⟩
    rintro a ha b hb rfl
    exact h.layout.external _ (resources.member ha) (planBatch.member hb)
  have step := heap.exchange (γ := γ) (planBatch.covers plan) unique
    (fun _ _ mem => (List.mem_append.mp mem).elim (resources.valid h) (planBatch.valid next))
    (by
      intro k mem
      rw [List.map_append,List.mem_append] at mem
      rcases mem with obj | shared
      · right
        rcases resources.member obj with site|⟨_,eq⟩|⟨_,hx,_⟩
        · exact site.1
        · rw [← eq]; simp [Fresh.before,state,table]
        · cases hx
      · exact .inl (planBatch.member shared)) built.other built.runtime
  unfold usingPlan
  rw [show concrete.own = representation from rfl,show concretePlan.own = budget from rfl]
  unfold representation budget
  rw [show g.state.plan = g.r from rfl]
  iintro ⟨W,B⟩
  imod step $$ [$W $B] with ⟨W,T⟩
  imodintro
  ihave ⟨V,B⟩ := (tickets.append _ _).1 $$ T
  iframe

theorem exceptionRuntime (h : PlanAt g.f.before g.r b) (empty : g.f.sc = {}) :
    (⟨g.f.bs,g.f.rest⟩ : Memory).constantFloor = none := by
  have rt := h.destroyed.runtime
  simp only [Memory.constantFloor,Fresh.before,empty] at rt
  exact rt

theorem exceptionPlan (h : PlanAt g.f.before g.r b) (empty : g.f.sc = {}) :
    PlanAt g.exception g.r b :=
  h.transport (fun _ _ lt => failed_prior lt) (exceptionRuntime h empty)

theorem constructor {p : Program} (link : Header.Linked library p) :
    Constructor p concrete concretePlan := by
  have own : concretePlan.own = budget := rfl
  constructor
  · intro γ g b k vs i ref bound live room type reference count ordinary legal ok pos le
    rw [own]
    refine Rule.inspect (budget.read (b := b) (q := g.r) (m := g.f.before) live) ?_
    intro plan
    have h := result_ready plan pos le
    have post := result_plan plan
    refine Rule.lift (exit := .fall) (out := g.result b) (word := [])
      (success link plan room type reference count ordinary legal ok le) ?_
    unfold successPost
    iintro ⟨W,B⟩
    imod issue plan (created plan) h post $$ [$W $B] with ⟨W,V⟩
    imodintro
    iframe
    ipureintro
    exact ⟨rfl,rfl,created plan,h.layout,post.layout⟩
  · intro γ g b k vs i ref bound rest live room type reference count ordinary zero safe empty next
    rw [own]
    refine Rule.inspect (budget.read (b := b) (q := g.r) (m := g.f.before) live) ?_
    intro plan
    have failed := failure (vs := vs) link plan room type reference count ordinary zero safe
    refine Rule.lift (exit := .raised g.ex) (out := g.exception) (word := [])
      (failed.trans (failed_scope empty next)) ?_
    unfold failurePost
    rw [own]
    let mid := Method.padded (⟨g.f.bs,g.f.rest⟩ : Memory) 8
    have same (j : Nat) (lt : j < g.f.bs.size) : mid.blocks[j]? = g.f.bs[j]? :=
      Object.holes_at lt 8
    have rt : mid.constantFloor = none := exceptionRuntime plan empty
    have kept : PlanAt mid g.r b := plan.transport (fun j _ => same j) rt
    have sz : mid.blocks.size = g.table := Method.padded_size
    have rights := Catch.issue (m := mid) (x := 71) (γ := γ) (by rw [sz]; simp [table]) rt
    rw [sz] at rights
    iintro ⟨W,B⟩
    imod budget.exchange plan kept (fun j _ => same j) $$ [$W $B] with ⟨W,B⟩
    imod rights $$ W with ⟨W,E⟩
    imodintro
    unfold exception
    iframe
    ipureintro
    exact ⟨rfl,rfl,rfl,(exceptionPlan plan empty).layout,
      fun _ lt => failed_prior lt,fun _ lo hi => failed_hole lo hi⟩

end Theseus.Library.Mini.Growth
