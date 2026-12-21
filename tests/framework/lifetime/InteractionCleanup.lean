import GrowthActive

/-! The two destruction proofs start at the same live request and expose
the same active cursor. The prefix loop has no access to the choice made
here. A release is charged after entry and before the lexical scope exits. -/
noncomputable section
namespace GrowthReplay.InteractionCleanup
open Theseus Library Library.Mini Framework.LifetimeComposition Framework.LifetimeGrowth
open Logic Logic.Indexed Applications.Rebuild.Scan

def Operation (p : Program) : Prop :=
  ∀ {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {n : Nat}
    {last : Option Item} {i : Info} {order : List Nat} {stack vs : Stack} {k : Code},
    Ready m s q → PlanAt m q.plan b → b.Legal → m.blocks[0]? = some none →
    Grow.Input Tracked.Members m s q last → 0 < n → n ≤ limit → Grow.count q last ≤ n →
    gather order stack = ([.ptr s.loc,.num n,.ptr (Grow.arg last)],vs) →
    Object.Ordinary k → (∀ j, escapesCleanup (Catch.object j) k = false) →
    m.blocks.size+9*q.size+24 ≤ 2^31 → Checked p m s q b n last i order stack vs k

def Retire (p : Program) : Prop :=
  ∀ {m : Memory} {s : Site} {q : Mini.State} {b : Budget} {k : Code} {vs : Stack},
    Ready m s q → PlanAt m q.plan b → b.Legal → m.blocks.size+2*q.size+2 ≤ 2^31 →
    ∃ out, Active p m s q b k vs ∧
      Segment p (active m s k vs).state (.live k vs out) (releases q.items) ∧
      Reclaim m out (2*q.size+2) (q.touches s) (q.owns s) ∧ Expired m out (q.owns s) ∧
      PlanAt out q.plan (counted b q.items) ∧
      ∀ γ, IndexedCut γ p (Framework.LifetimeGrowth.outside m (q.touches s))
        (request m s k vs) ⟨k,vs,.fall,out⟩ (Own s q b γ)
        (budget γ q.plan (counted b q.items)) (s.entry :: releases q.items)

variable {p : Program}

/-- Use the original explicit body proof. Entry changes the header, and
    the body pays for the loop, table release and member teardown. -/
theorem manual (link : Header.Linked library p) : Retire p := by
  intro m s q b k vs h plan legal room
  have entry := GrowthReplay.enter (k:=k) (vs:=vs) link h plan (by omega)
  have begin := h.layout.vector.direct.during_change (W := q.touches s)
    (.inl (.inl (by simp [Site.owns,Site.loc])))
  obtain ⟨ready,current⟩ := Destruction.active h plan
  obtain ⟨out,body,change,charged⟩ := Destruction.body (k:=k) (vs:=vs)
    link ready current legal
    (by simpa [Destruction.during,Method.Direct.during,OneField.replace] using room)
  have final := begin.trans change
  rw [Nat.zero_add] at final
  have freed := final.mono (V:=q.touches s) (F:=q.owns s) (fun _ a => a) (fun _ a => .inr a)
  exact ⟨out,entry,body,freed,h.destroy_exact charged freed,charged,fun γ =>
    ⟨entry.run.trans body,reclaim freed,usingPlan.retire h plan charged freed.same⟩⟩

/-- The compositional proof instead uses the indexed loop and the
    empty-prefix cut at the actual release instruction. -/
theorem composed (link : Header.Linked library p) : Retire p := by
  intro m s q b k vs
  exact GrowthReplay.retire (k:=k) (vs:=vs) link

open Theseus.Library.Dynamic

variable {m : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}
  {k rest : Code} {vs : Stack} {code : Int}

/-- At the failing scan the first pending action is the index, then
    the temporary, then the suspended exception resumes after expiration.
    Keep the active body path and permission exchange at this endpoint. -/
theorem unwind (cleanup : Retire p) (f : Frame m s q t u j b)
    (room : m.blocks.size+1+2*u.size+2 ≤ 2^31)
    (next : nextUnwind (Catch.object m.blocks.size) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) (code : Int) :
    let ex := Catch.object m.blocks.size
    let resume := Instr.expire :: .propagate ex :: rest
    let before := cleared m code j
    ∃ out, Segment p (.live (.propagate ex :: k) vs (raised m code))
        (.live resume vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code ∧ Active p before t u b resume vs ∧
      Segment p (active before t resume vs).state (.live resume vs out) (releases u.items) ∧
      ∀ γ, IndexedCut γ p (Framework.LifetimeGrowth.outside before (u.touches t))
        (request before t resume vs) ⟨resume,vs,.fall,out⟩ (Own t u b γ)
        (budget γ u.plan (counted b u.items)) (t.entry :: releases u.items) := by
  intro ex resume before
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have indexAt := f.slot.transport (out := raised m code)
    (prior _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose) f.original.runtime
  have start := ScalarExit.destroy (p := p) (vs := vs) (k := .destroy dtorName (.loc t.loc) :: resume)
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ indexAt.nz indexAt.present
  have keep (r) (free : r ≠ j) : Kept m before r :=
    fun lt => (released_other _ free).trans (prior r lt)
  have size : before.blocks.size = m.blocks.size+1 := by
    simp [before,cleared,released_size,raised,install]
  have tmp : Ready before t u :=
    f.tmp.transport (fun r hit => keep r (by rintro rfl;exact f.outside.2 hit)) f.tmp.runtime
  have plan : PlanAt before u.plan b := by
    rw [f.shared]
    exact f.plan.transport (fun r hit => keep r (by rintro rfl;exact f.outside.1 (.inr hit))) f.tmp.runtime
  obtain ⟨out,entry,body,change,exact,final,cut⟩ :=
    cleanup (k:=resume) (vs:=vs) tmp plan f.legal (by rwa [size])
  have after : PlanAt out q.plan (counted b u.items) := f.shared ▸ final
  have apart : j ≠ t.root := by
    rintro rfl
    exact f.outside.2 (.inl (.inl (by simp [Site.owns])))
  have order := Framework.Retirement.Pair.order (scope.keep (out:=raised m code) rfl)
    indexAt.present rfl (f.tmp.extend prior f.tmp.runtime).layout.vector.direct.present rfl apart
  refine ⟨out,Framework.Retirement.raised order (by simp) next (start.trans (cut 0).path),
    ⟨change,change.dead _ (released_at indexAt.present),exact,f.original.replan after.layout ?_,
      after,?_,t.entries_once tmp.layout.legal.separate⟩,entry,body,cut⟩
  · intro r own lt
    exact (change.same r (by omega) (fun hit => f.original_free own (.inl hit))).trans
      (keep r (by rintro rfl;exact f.outside.1 (.inl own)) lt)
  · rw [change.same _ (by omega) f.tmp.outside]
    have lt : j < m.blocks.size := (Array.getElem?_eq_some_iff.mp f.slot.present).choose
    exact (released_other _ (Nat.ne_of_gt lt)).trans (installed _ _)

#print axioms manual
#print axioms composed
#print axioms unwind
end GrowthReplay.InteractionCleanup
