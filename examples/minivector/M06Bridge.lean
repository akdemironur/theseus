import M05Access

/-! The executable proof rules use typed slots. Build them solely from the
reviewed memory predicates, then forget the proof-specific information at
the caller's cut. -/
namespace App
open Theseus Library.Mini

private theorem planSlots {m : Memory} {r : Plan} {b d : Int}
    (rt : m.constantFloor = none) (h : planAt m r b d) : PlanAt m r ⟨-1,b,d⟩ := by
  obtain ⟨nz,obj,a,c,z⟩ := h
  exact ⟨⟨⟨nz,obj,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,
      ⟨.num (-1),a⟩,⟨.num b,c⟩,⟨.num d,z⟩⟩,
    ⟨Nat.succ_ne_zero _,a,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
    ⟨Nat.succ_ne_zero _,c,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
    ⟨Nat.succ_ne_zero _,z,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩

private theorem itemSlots {m : Memory} {r : Plan} {x : Item}
    (rt : m.constantFloor = none) (h : itemAt m r x) : ItemAt m r x := by
  obtain ⟨nz,obj,payload,plan⟩ := h
  exact ⟨⟨⟨nz,obj,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,
      ⟨.num x.value,payload⟩,⟨.ptr r.loc,plan⟩⟩,
    ⟨Nat.succ_ne_zero _,payload,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
    ⟨Nat.succ_ne_zero _,plan,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩

private theorem backing {m : Memory} {q : Vector} (rt : m.constantFloor = none)
    (pos : 0 < q.cap) (legal : q.Legal) (h : tableAt m q) :
    Library.Dynamic.Simple m q.table ∧ Backing m q.table q.items q.cap := by
  obtain ⟨nz,b,obj,storage,ty,size,phase,gen,scalar,elements,fields,pending,whole,dtor,root,cells⟩ := h
  have plain : Library.Dynamic.Plain b := ⟨phase,scalar,elements,fields,pending,whole,dtor,root⟩
  have extent := size.trans (slots_length legal.space).symm
  refine ⟨⟨rt,b,obj,plain⟩,.live (b := b) ⟨pos,legal.limit,legal.space,
    ⟨⟨nz,obj,storage,ty,extent⟩,plain,?_⟩⟩⟩
  intro i a hit
  have bound : i < b.size := by
    rw [extent]
    exact (List.getElem?_eq_some_iff.mp hit).choose
  exact ⟨nz,obj,bound,ty,gen,by rw [Memory.cellPhase,scalar]; exact phase,cells i a hit,trivial,rt⟩

theorem toReady {xs : List Int} {b d : Int} {m : Memory} {s : Site} {q : Vector}
    (ok : allowed xs b d) (h : entry m s q xs b d) : Ready m s q ∧ PlanAt m q.plan ⟨-1,b,d⟩ := by
  obtain ⟨valuesEq,full,vector,plan,_,rt,_⟩ := h
  obtain ⟨nz,obj,p,t,n,c,table,items,sep,apart,external,distinct⟩ := vector
  obtain ⟨nonempty,upper,supported,_,_⟩ := ok
  have len : q.size = xs.length := by rw [← valuesEq]; simp [Library.Mini.State.size,Library.Mini.State.contents,values]
  have pos : 0 < q.cap := by omega
  have legal : q.Legal := by
    refine ⟨Nat.le_of_eq full,by omega,?_,sep,apart⟩
    intro x mem
    apply supported
    rw [← valuesEq]
    exact List.mem_map.mpr ⟨x,mem,rfl⟩
  have fields : VectorAt m s q :=
    ⟨⟨⟨nz,obj,Nat.zero_lt_one,rfl,.inl rfl,rfl,rfl,rfl,rt⟩,⟨.ptr q.plan.loc,p⟩,
        ⟨.ptr q.ptr,t⟩,⟨.num q.size,n⟩,⟨.num q.cap,c⟩⟩,
      ⟨Nat.succ_ne_zero _,p,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
      ⟨Nat.succ_ne_zero _,t,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
      ⟨Nat.succ_ne_zero _,n,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩,
      ⟨Nat.succ_ne_zero _,c,Nat.zero_lt_one,rfl,rfl,rfl,rfl,trivial,rt⟩⟩
  have budget := planSlots rt plan
  have live : ∀ x ∈ q.items, ItemAt m q.plan x := fun x mem => itemSlots rt (items x mem)
  obtain ⟨plain,storage⟩ := backing rt pos legal table
  exact ⟨⟨⟨fields.layout,budget.layout,fun x mem => (live x mem).layout,by omega,
    fun _ => plain,legal,external,distinct⟩,fields,storage,live⟩,budget⟩

theorem fromPlan {m : Memory} {r : Plan} {b d : Int}
    (h : PlanAt m r ⟨-1,b,d⟩) : planAt m r b d :=
  ⟨h.layout.direct.nz,h.layout.direct.present,h.allocations.present,h.copies.present,h.destroyed.present⟩

private theorem fromBacking {m : Memory} {q : Vector} (h : Backing m q.table q.items q.cap)
    (pos : 0 < q.size) : tableAt m q := by
  rcases q with ⟨r,j,xs,cap⟩
  cases h with
  | zero => exact (Nat.lt_irrefl 0 pos).elim
  | @live _ b _ _ t =>
    have a := t.table.allocated
    have plain := t.table.plain
    have nonempty : 0 < (slots xs cap).length := by rw [slots_length t.space]; exact t.positive
    have gen := (t.table.slot 0 _ (List.getElem?_eq_getElem nonempty)).gen
    exact ⟨a.nz,b,a.present,a.storage,a.ty,a.extent.trans (slots_length t.space),plain.live,gen,
      plain.scalar,plain.elements,plain.fields,plain.pending,plain.whole,plain.destructor,plain.root,
      fun i d hit => (t.table.slot i d hit).stored⟩

theorem fromReady {m : Memory} {s : Site} {q : Vector}
    (h : Ready m s q) (pos : 0 < q.size) : vectorAt m s q := by
  have v := h.vector
  refine ⟨v.layout.direct.nz,v.layout.direct.present,v.plan.present,v.data.present,v.count.present,
    v.capacity.present,fromBacking h.table pos,?_,h.layout.legal.separate,h.layout.legal.distinct,
    h.layout.external,h.layout.distinct⟩
  intro x mem
  have i := h.items x mem
  exact ⟨i.layout.direct.nz,i.layout.direct.present,i.payload.present,i.plan.present⟩

end App
