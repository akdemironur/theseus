import Theseus.Library.Mini.GrowthAllocate
import Theseus.Library.Mini.Occupied

/-! Publish a completed temporary and schedule exactly its destructor.
The shared budget and all pre-existing vector allocations survive. -/
namespace Theseus.Library.Mini.Growth
open Logic Logic.Indexed

def result (g : Growth) (b : Budget) : Memory :=
  let m := g.close (g.stored b)
  ⟨m.blocks.setIfInBounds g.f.bs.size (some (g.f.site.header .live)),
    g.f.scheduled :: g.f.rest⟩

variable {g : Growth} {b : Budget} {j : Nat} {p : Program} {i : Info}
  {ref bound : Expr} {k : Code} {vs : Stack}

theorem publish {m : Memory} {f : Fresh}
    (scopes : m.scopes = f.named :: f.rest)
    (header : m.blocks[f.site.loc.block]? = some (some (f.site.header .constructing))) :
    m.onExit dtorName (.loc f.site.loc) =
      ⟨m.blocks.setIfInBounds f.bs.size (some (f.site.header .live)),f.scheduled :: f.rest⟩ := by
  simp only [Memory.onExit,Memory.markLive,header,scopes]
  rfl

theorem register (h : PlanAt g.f.before g.r b) :
    (g.close (g.stored b)).onExit dtorName (.loc g.f.site.loc) = g.result b := by
  have header := (stored_vector h).layout.direct.present
  have present := (close_prior (m := g.stored b) (g := g) (j := g.f.site.loc.block)
    (by simp [Fresh.site,Site.loc])).trans header
  exact publish (m := g.close (g.stored b)) (f := g.f) rfl present

theorem result_size (h : PlanAt g.f.before g.r b) :
    (g.result b).blocks.size = g.f.bs.size+9 := by simp [result,stored_size h]

theorem result_header (h : PlanAt g.f.before g.r b) :
    (g.result b).blocks[g.f.site.loc.block]? = some (some (g.f.site.header .live)) := by
  simp [result,Site.loc,Fresh.site,stored_size h]

theorem keep (ne : g.f.bs.size ≠ j) :
    (g.result b).blocks[j]? = (g.close (g.stored b)).blocks[j]? := by
  simp [result,ne]

theorem result_member (ne : g.f.bs.size ≠ j) (hi : j ≤ g.f.bs.size+4) :
    (g.result b).blocks[j]? = (g.stored b).blocks[j]? :=
  (keep ne).trans (close_prior (by omega))

theorem result_runtime (h : PlanAt g.f.before g.r b) :
    (g.result b).constantFloor = none := by
  have rt := h.destroyed.runtime
  simp only [Memory.constantFloor,result,Fresh.scheduled,Memory.schedule,
    Fresh.named,Fresh.before] at rt ⊢
  exact rt

theorem result_vector (h : PlanAt g.f.before g.r b) :
    VectorAt (g.result b) g.f.site g.state := by
  have v := stored_vector h
  have rt : (g.result b).constantFloor = none := result_runtime h
  have p := v.plan.transport (out := g.result b) (result_member
    (by simp [Site.plan,Fresh.site]) (by simp [Site.plan,Fresh.site])) rt
  have d := v.data.transport (out := g.result b) (result_member
    (by simp [Site.data,Fresh.site]) (by simp [Site.data,Fresh.site])) rt
  have c := v.count.transport (out := g.result b) (result_member
    (by simp [Site.count,Fresh.site]) (by simp [Site.count,Fresh.site])) rt
  have a := v.capacity.transport (out := g.result b) (result_member
    (by simp [Site.capacity,Fresh.site]) (by simp [Site.capacity,Fresh.site])) rt
  exact ⟨⟨⟨nonzero h,result_header h,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,
    ⟨_,p.present⟩,⟨_,d.present⟩,⟨_,c.present⟩,⟨_,a.present⟩⟩,p,d,c,a⟩

theorem result_prior (h : PlanAt g.f.before g.r b) (lt : j < g.f.bs.size) :
    (g.result b).blocks[j]? = (g.charged b).blocks[j]? :=
  (result_member (Nat.ne_of_gt lt) (by omega)).trans (stored_prior h
    (by unfold table; omega) (by simp [Fresh.site,Site.data]; omega))

theorem result_plan (h : PlanAt g.f.before g.r b) :
    PlanAt (g.result b) g.r (b.spend .allocation) :=
  (paid h).1.transport (fun _ own _ => result_prior h (h.layout.bound own)) (result_runtime h)

theorem result_ready (h : PlanAt g.f.before g.r b) (pos : 0 < g.cap) (legal : g.cap ≤ limit) :
    Ready (g.result b) g.f.site g.state := by
  have v := result_vector h
  have table : Backing (g.result b) g.table [] g.cap :=
    (Backing.live (stored_table h pos legal)).transport
      ((keep (by simp [table])).trans close_last) v.data.runtime
  refine Ready.build v (result_plan h).layout table (by simp [state])
    ⟨Nat.zero_le _,legal,by simp [state],.nil,by simp [state,Mini.inside]⟩ ?_ ?_
  · rintro j (member | ⟨_,rfl⟩ | ⟨_,hx,_⟩)
    · exact apart h member.1
    · exact apart h (by simp [state,Growth.table])
    · cases hx
  · rintro j own (⟨_,rfl⟩ | ⟨_,hx,_⟩)
    · have upper : g.state.table ≤ g.f.bs.size+4 := own.2
      simp [state,Growth.table] at upper
    · cases hx

theorem created (h : PlanAt g.f.before g.r b) : g.Created (g.result b) := by
  refine ⟨rfl,result_runtime h,result_size h,?_,?_⟩
  · intro j lo hi
    rw [keep (by omega)]
    unfold table at hi
    have fin : j = g.f.bs.size+5 ∨ j = g.f.bs.size+6 ∨ j = g.f.bs.size+7 := by omega
    rcases fin with rfl|rfl|rfl
    · simp [close,self,arg,stored_size h]
    · simp [close,self,arg,stored_size h]
    · simp only [close,arg,self,Array.getElem?_setIfInBounds_ne (by omega : g.f.bs.size+5 ≠ g.f.bs.size+7),
        Array.getElem?_setIfInBounds_ne (by omega : g.f.bs.size+6 ≠ g.f.bs.size+7)]
      rw [stored_prior h (by simp [table]) (by simp [Fresh.site,Site.data])]
      exact (paid h).2.retired _ (by rw [inside_size]) (by rw [paid_size h]; simp [table])
  · intro j lt no
    rw [result_prior h lt,(paid h).2.same _ (by rw [inside_size]; omega) no]
    exact g.earlier _ _ lt

theorem success (link : Header.Linked library p) (plan : PlanAt g.f.before g.r b)
    (room : g.f.bs.size+9 ≤ 2^31) (type : i.ty = ty)
    (reference : Eval p ref g.f.destination (.loc g.r.loc) g.f.destination)
    (count : Eval p bound g.f.destination (.num g.cap) g.f.destination)
    (ordinary : Object.Ordinary k) (legal : b.Legal) (ok : b.allocations ≠ 0)
    (limitOK : g.cap ≤ limit) :
    To p (.live (.exec (g.stmt i ref bound) :: k) vs g.f.before)
      (.live k vs (g.result b)) := by
  refine (charge link plan room type reference count ordinary legal ok).trans ?_
  refine (assign_step plan room limitOK _ _).trans ((stored_exit plan).normal.trans ?_)
  refine (To.register dtorName (.loc g.f.site.loc)).trans ?_
  rw [register plan]
  refine RecordLocal.finish (id := g.f.id) (cls := cls) ?_
  simp only [Memory.phaseAt,result_header plan,show g.f.site.loc.block ≠ 0 from nonzero plan]
  rfl

end Theseus.Library.Mini.Growth
