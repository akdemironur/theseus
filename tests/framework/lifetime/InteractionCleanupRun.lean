import InteractionCleanupFill

/-! All four providers prove the same operational judgment and project
    to the same open contract. Table refusal has no temporary. Success
    uses the original publication proof. Only a funded refusal has a
    completed temporary to unwind, including at prefix length zero. -/
noncomputable section
namespace GrowthReplay.InteractionCleanup
open Theseus Library Library.Mini Mini.Grow Framework.LifetimeGrowth Logic Logic.Indexed
open Applications.Rebuild
variable {p : Program}

theorem run (link : Header.Linked library p) (copy : InteractionLoop.CopyPrefix p)
    (cleanup : Retire p) : Operation p := by
  intro m s q b n last i order stack vs k old credits legal reserved source pos bound cap actual
    ordinary safe room
  by_cases zero : b.allocations = 0
  · have path := no_table (i:=i) link old credits zero actual ordinary safe (by omega)
    obtain ⟨change,current,same⟩ := refused_rollback old credits n (arg last)
    refine ⟨_,_,_,_,.table zero change current same,fun γ => ⟨path,?_,refund change old credits same⟩⟩
    exact added (change.effect.widen (fun _ hit => Or.inr hit))
  rcases fill (i:=i) link copy cleanup old credits legal zero reserved source pos bound cap actual
      ordinary safe (by omega) with built | rolled
  · obtain ⟨mid,v,paid,ready,steps,len,values,front⟩ := built
    have size := ready.frontier.size
    rw [temp_size] at size
    have max := count_max q last
    obtain ⟨out,move,change,after,charge⟩ :=
      Applications.Rebuild.commit (vs:=vs) link old ready ordinary (by omega)
    have path := front.trans move
    rw [List.nil_append,temporary_site] at path
    exact ⟨_,_,_,_,.success zero steps len values ready.frontier.cap change after charge
      (completed_once m old.layout.legal.separate),fun _ =>
      ⟨path,added change.effect,publish_storage change old credits after charge⟩⟩
  · obtain ⟨v,out,paid,final,d,code,lt,values,steps,halt,path,change,after,charge,once,dead⟩ := rolled
    exact ⟨_,_,_,_,.rolled zero lt values steps halt change after charge once dead,fun _ =>
      ⟨path,added (change.effect.widen (fun _ hit => Or.inr hit)),refund change old credits charge⟩⟩

theorem direct (link : Header.Linked library p) : Operation p :=
  run link (InteractionLoop.explicit link) (manual link)

theorem inferredLoop (link : Header.Linked library p) : Operation p :=
  run link (InteractionLoop.inferred link) (manual link)

theorem composedCleanup (link : Header.Linked library p) : Operation p :=
  run link (InteractionLoop.explicit link) (composed link)

theorem both (link : Header.Linked library p) : Operation p :=
  run link (InteractionLoop.inferred link) (composed link)

theorem spec (operation : Operation p) : Grow.Spec p concrete concretePlan Tracked.Members := by
  intro γ m s q b n last k vs live valid legal reserved source pos bound cap ordinary safe room
    i order stack actual
  refine Rule.inspect (usingPlan.read (m:=m) (s:=s) (q:=q) (b:=b) live valid) ?_
  rintro ⟨old,credits⟩
  obtain ⟨e,out,w,rights,status,cut⟩ :=
    operation (i:=i) old credits legal reserved source pos bound cap actual ordinary safe room
  exact (cut γ).rule (post:=Grow.post concrete concretePlan γ m s q b n last 0)
    (fun _ => status.post γ)

theorem directSpec : Grow.Spec program concrete concretePlan Tracked.Members :=
  spec (direct linked)
theorem inferredLoopSpec : Grow.Spec program concrete concretePlan Tracked.Members :=
  spec (inferredLoop linked)
theorem composedCleanupSpec : Grow.Spec program concrete concretePlan Tracked.Members :=
  spec (composedCleanup linked)
theorem bothSpec : Grow.Spec program concrete concretePlan Tracked.Members :=
  spec (both linked)

/-- On the chosen failing call, rule out both an omitted action and a
    bill that skips any part of the destructor. The cut refers to the
    very same state, exception object, resources and observed word. -/
theorem reject {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {n : Nat}
    {last : Option Item} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code}
    (call : Checked p m s q b n last i order stack vs k)
    (funded : b.allocations ≠ 0) (short : ¬Enough (b.spend .allocation) (count q last)) :
    ∃ (v : Mini.State) (d : Nat) (code : Int) (out : Memory) (charged : Budget),
      let j := m.blocks.size+13+7*v.size+d
      v.size < count q last ∧
      (d = 2 ∧ code = 71 ∨ d = 7 ∧ code = 72) ∧
      (∀ wrong : Word, wrong.length ≤ v.size → events m v.items ≠ wrong) ∧
      (∀ fee : Nat, fee < 2*v.size+2 → out.blocks.size ≠ j+1+fee) ∧
      RolledBack m out q.plan (16+9*v.size+d) j code ∧
      ∀ γ, IndexedCut γ p (Framework.LifetimeGrowth.outside m (q.touches s))
        (input m i order stack k) ⟨k,vs,.raised (Catch.object j),out⟩
        (Own s q b γ) (FailedOwn s q charged j code γ) (events m v.items) := by
  obtain ⟨e,out,w,rights,status,cut⟩ := call
  cases status with
  | table zero => contradiction
  | success _ bill len => exact (short (len ▸ enough bill)).elim
  | @rolled _ v paid final d code _ lt _ _ stop change _ _ _ _ =>
    refine ⟨v,d,code,_,counted final v.items,lt,?_,?_,?_,change,cut⟩
    · cases stop <;> simp
    · intro wrong omission bad
      have size : (events m v.items).length = v.size+1 := by simp [events,releases,Mini.State.size]
      rw [bad] at size
      omega
    · intro fee under
      rw [change.effect.size]
      omega

#print axioms run
#print axioms direct
#print axioms inferredLoop
#print axioms composedCleanup
#print axioms both
#print axioms spec
#print axioms directSpec
#print axioms inferredLoopSpec
#print axioms composedCleanupSpec
#print axioms bothSpec
#print axioms reject
end GrowthReplay.InteractionCleanup
