import GrowthActive

/-! Apply the indexed retirement cut at the real unwind cursor.
    The original vector and exception remain live across release. -/
noncomputable section
namespace GrowthReplay
open Theseus Library Library.Mini Framework.LifetimeComposition Framework.LifetimeGrowth
open Logic Logic.Indexed Theseus.Library.Dynamic Applications.Rebuild.Scan

variable {p : Program} {m : Memory} {s t : Site} {q u : Mini.State} {j : Nat} {b : Budget}
  {k rest : Code} {vs : Stack} {code : Int}

theorem drop (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy "" (.loc ⟨j,0⟩) :: .destroy dtorName (.loc t.loc) :: k)
        vs (raised m code)) (.live k vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code ∧ Active p (cleared m code j) t u b k vs ∧
      ∀ γ, IndexedCut γ p (Framework.LifetimeGrowth.outside (cleared m code j) (u.touches t))
        (request (cleared m code j) t k vs) ⟨k,vs,.fall,out⟩ (Own t u b γ)
        (budget γ u.plan (counted b u.items)) (t.entry :: releases u.items) := by
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have indexAt := f.slot.transport (out := raised m code)
    (prior _ (Array.getElem?_eq_some_iff.mp f.slot.present).choose) f.original.runtime
  have start := ScalarExit.destroy (p := p) (vs := vs) (k := .destroy dtorName (.loc t.loc) :: k)
    ⟨⟨rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩ indexAt.nz indexAt.present
  have keep (r) (free : r ≠ j) : Kept m (cleared m code j) r :=
    fun lt => (released_other _ free).trans (prior r lt)
  have size : (cleared m code j).blocks.size = m.blocks.size+1 := by
    rw [cleared,released_size]
    simp [raised,install]
  have tmp : Ready (cleared m code j) t u :=
    f.tmp.transport (fun r hit => keep r (by rintro rfl;exact f.outside.2 hit)) f.tmp.runtime
  have plan : PlanAt (cleared m code j) u.plan b := by
    rw [f.shared]
    exact f.plan.transport (fun r hit => keep r (by rintro rfl;exact f.outside.1 (.inr hit))) f.tmp.runtime
  obtain ⟨out,entry,_,change,exact,final,cut⟩ :=
    retire (k := k) (vs := vs) link tmp plan f.legal (by rwa [size])
  have after : PlanAt out q.plan (counted b u.items) := f.shared ▸ final
  refine ⟨out,start.trans (cut 0).path,⟨change,change.dead _ (released_at indexAt.present),
    exact,f.original.replan after.layout ?_,after,?_,t.entries_once tmp.layout.legal.separate⟩,
    entry,cut⟩
  · intro r own lt
    exact (change.same r (by omega) (fun hit => f.original_free own (.inl hit))).trans
      (keep r (by rintro rfl;exact f.outside.1 (.inl own)) lt)
  · rw [change.same _ (by omega) f.tmp.outside]
    have lt : j < m.blocks.size := (Array.getElem?_eq_some_iff.mp f.slot.present).choose
    exact (released_other _ (Nat.ne_of_gt lt)).trans (installed _ _)


theorem unwind (link : Header.Linked library p) (f : Frame m s q t u j b)
    (room : m.blocks.size + 1 + 2*u.size + 2 ≤ 2^31)
    (next : nextUnwind (Catch.object m.blocks.size) k = .cleanup [.leave] rest)
    (scope : ScopeOf m t j) (code : Int) :
    let ex := Catch.object m.blocks.size
    ∃ out, Segment p (.live (.propagate ex :: k) vs (raised m code))
        (.live (.expire :: .propagate ex :: rest) vs out) (t.entry :: releases u.items) ∧
      Dropped m out s q t u j b code ∧
      Active p (cleared m code j) t u b (.expire :: .propagate ex :: rest) vs := by
  let ex := Catch.object m.blocks.size
  obtain ⟨out,run,done,entry,_⟩ := drop (vs:=vs)
    (k:=.expire :: .propagate ex :: rest) (code:=code) link f room
  have prior (r) : Kept m (raised m code) r := by
    intro lt
    simp [raised,install,Array.getElem?_push,Nat.ne_of_lt lt]
  have present := f.slot.present
  have tmp : (raised m code).blocks[t.root]? = some (some (t.header .live)) :=
    (f.tmp.extend prior f.tmp.runtime).layout.vector.direct.present
  have cursor := (prior _ (Array.getElem?_eq_some_iff.mp present).choose).trans present
  have apart : j ≠ t.root := by
    rintro rfl
    exact f.outside.2 (.inl (.inl (by simp [Site.owns])))
  have order := Framework.Retirement.Pair.order (scope.keep (out:=raised m code) rfl)
    cursor rfl tmp rfl apart
  exact ⟨out,Framework.Retirement.raised order (by simp) next run,done,entry⟩

#print axioms unwind
end GrowthReplay
