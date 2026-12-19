import Theseus.Library.Mini.RelocateDrop

/-! Recover the entire original representation and the external plan
after destroying the temporary. The exception is the sole live addition
to the caller's store. -/
namespace Theseus.Library.Mini.Relocate
open Logic Logic.Indexed

variable {p : Program} {m mid out : Memory} {s : Site} {q u : State} {b : Budget}
  {n j : Nat} {k : Code} {vs : Stack}

namespace Frontier

theorem rollback (a : Frontier m mid s q u n b) (gone : Drop m mid out u) :
    Grow.RolledBack m (strip m out) q.plan (13+8*u.size) (mid.blocks.size+1) 71 := by
  have start := a.size
  have extent := error_size mid
  have size : out.blocks.size = m.blocks.size+(13+8*u.size) := by rw [gone.size,extent];omega
  have prior (j) (lt : j < m.blocks.size) (no : ¬q.plan.owns j) :
      out.blocks[j]? = m.blocks[j]? := by
    have free : ¬u.touches (site m) j := by
      rintro (own|pl)
      · exact Nat.not_lt_of_ge (a.fresh _ own) lt
      exact no (a.shared ▸ pl)
    exact (gone.same j (by omega) free).trans ((error_prior (by omega : j < mid.blocks.size)).trans
      (a.earlier lt no))
  refine ⟨⟨rfl,size,?_,prior,?_⟩,by omega,?_⟩
  · intro j dead
    exact (prior j (Array.getElem?_eq_some_iff.mp dead).choose
      (fun pl => (a.base.ready.occupied (.inr pl)).live dead)).trans dead
  · intro j lo hi ne
    change j < out.blocks.size at hi
    change out.blocks[j]? = _
    rcases Nat.lt_or_ge j mid.blocks.size with lt|ge
    · by_cases owned : u.owns (site m) j
      · exact gone.freed _ owned
      exact gone.dead _ ((error_prior lt).trans (a.effect.holes _ lo lt owned))
    by_cases same : j = mid.blocks.size
    · subst j
      apply gone.dead
      simp [error,Dynamic.install,Method.padded,Object.holes,Array.getElem?_push]
    exact gone.holes _ (by omega) hi
  · have free : ¬u.touches (site m) (mid.blocks.size+1) :=
      fun hit => Nat.not_lt_of_ge (Nat.le_succ _) (a.tmp.present hit)
    exact (gone.same _ (by omega) free).trans (error_last mid)

theorem restored (a : Frontier m mid s q u n b) (gone : Drop m mid out u)
    (plan : PlanAt (strip m out) q.plan (counted (pay b (u.size+1)) u.items)) :
    Ready (strip m out) s q :=
  a.base.ready.replan plan.layout (fun _ own lt =>
    (a.rollback gone).effect.same _ lt (a.base.ready.layout.external _ own))

end Frontier

theorem site_eq (h : Ready m s q) : site (frame m s n) = tempSite m := by
  simp only [site,tempSite,(wrapper (n := n) h).size]

theorem rollback (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (frame m s n) mid s q u n b) (room : m.blocks.size+9*q.size+26 ≤ 2^31) :
    let j := m.blocks.size+12+6*u.size
    ∃ out, Segment p (.live (.propagate (Catch.object (mid.blocks.size+1)) ::
        allocAgain :: moveCode k) vs (error mid))
      (.live (.propagate (Catch.object j) :: k) vs out) ((tempSite m).entry :: releases u.items) ∧
      Grow.RolledBack m out q.plan (15+8*u.size) j 71 ∧ Ready out s q ∧
      PlanAt out q.plan (counted (pay b (u.size+1)) u.items) ∧
      ((tempSite m).entry :: releases u.items).Nodup ∧
      (∀ r, u.owns (tempSite m) r → out.blocks[r]? = some none) := by
  intro j
  have f := wrapper (n := n) h
  have sz := a.size
  rw [f.size] at sz
  have bound := a.bound
  obtain ⟨out,path,gone,plan⟩ := a.drop (k := k) (vs := vs) link (by omega)
  obtain ⟨intact,post,old⟩ := f.rollback h (a.rollback gone) (a.restored gone plan)
  have eq : mid.blocks.size+1 = j := by unfold j;omega
  rw [eq,show 2+(13+8*u.size) = 15+8*u.size by omega] at post
  rw [site_eq h] at path
  refine ⟨_,?_,post,old,Wrapper.close_plan h plan,
    (tempSite m).entries_once a.tmp.layout.legal.separate,?_⟩
  · rw [← eq]
    simpa only [List.append_nil] using path.trans (unwind (k := k) intact)
  · intro r own
    rw [← site_eq (n := n) h] at own
    exact Wrapper.close_preserves (gone.freed r own)

end Theseus.Library.Mini.Relocate
