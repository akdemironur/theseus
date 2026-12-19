import Theseus.Library.Mini.GrowCommit

/-! After the final scope exits, all three parameters, all private
call frames and the temporary are dead. Only the new dynamic table
and its live prefix may occupy slots above the original store. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

variable {p : Program} {m mid out : Memory} {s : Site} {q v : State}
  {b : Budget} {n j : Nat} {last : Addr} {k : Code} {vs : Stack}

theorem Completed.exact (old : Ready m s q) (current : Ready out s v)
    (shared : v.plan = q.plan)
    (same : ∀ j, j < m.blocks.size → ¬q.touches s j → out.blocks[j]? = m.blocks[j]?)
    (freed : ∀ j, q.dynamic j → out.blocks[j]? = some none) : Expired m out q.dynamic := by
  intro j
  constructor
  · rintro ⟨live,dead⟩
    have occupied : Occupied m j := live
    have hit : q.touches s j :=
      Classical.byContradiction (fun no => occupied.live ((same j occupied.lt no).symm.trans dead))
    rcases hit with (obj|dyn)|plan
    · exact ((current.vector.occupied obj).live dead).elim
    · exact dyn
    exact ((current.layout.plan.occupied (shared.symm ▸ plan)).live dead).elim
  exact fun dyn => ⟨old.occupied (.inl (.inr dyn)),freed j dyn⟩

theorem Committed.close (done : Committed (temp m s q n last) mid out s q)
    (a : Frontier (temp m s q n last) mid v 0) (h : Ready m s q)
    (next : Ready out s v) (budget : PlanAt out q.plan b) :
    let final := Grow.close m (afterScope (temp m s q n last) out)
    Completed m final s q v (17+7*v.size+2*q.size) ∧
    Ready final s v ∧ PlanAt final q.plan b := by
  intro final
  have ret := done.returning a h
  have shared : v.plan = q.plan := a.shared
  have fresh (j : Nat) (dyn : v.dynamic j) : m.blocks.size+3 ≤ j := by
    have low := a.fresh _ (.inr dyn)
    rwa [temp_size] at low
  have free (j : Nat) (lo : m.blocks.size ≤ j) (hi : j < m.blocks.size+3) : ¬v.touches s j := by
    rintro ((obj|dyn)|pl)
    · exact Nat.not_lt_of_ge lo (h.present (.inl (.inl obj)))
    · exact Nat.not_le_of_lt hi (fresh j dyn)
    · exact Nat.not_lt_of_ge lo (h.present (.inr (shared ▸ pl)))
  have current : Ready final s v :=
    close_Ready (next.leaveBlock (m := frame m s n last) (runtime h.runtime)) h.runtime free
  have charged : PlanAt final q.plan b :=
    close_plan (budget.leaveBlock (m := frame m s n last) (runtime h.runtime)) h.runtime
      (fun _ lo _ hit => Nat.not_lt_of_ge lo (h.present (.inr hit)))
  have same (j : Nat) (lt : j < m.blocks.size) (no : ¬q.touches s j) :
      final.blocks[j]? = m.blocks[j]? :=
    (close_other (j := j) (.inl lt)).trans
      ((done.keep a (by rw [temp_size]; omega) no).trans (a.original lt (fun pl => no (.inr pl))))
  have gone (j : Nat) (dyn : q.dynamic j) : final.blocks[j]? = some none :=
    ret.preserves (done.freed j (.inl dyn))
  have size : final.blocks.size = out.blocks.size := close_size
  refine ⟨⟨⟨rfl,?_,?_,same,?_⟩,fun j dyn => Nat.le_trans (by omega) (fresh j dyn),
    Completed.exact h current shared same gone,shared⟩,current,charged⟩
  · have cost : out.blocks.size = mid.blocks.size+(2*q.size+4) := done.size
    rw [size,cost,a.size,temp_size]
    omega
  · intro j dead
    exact (same j (Array.getElem?_eq_some_iff.mp dead).choose
      (fun hit => (h.occupied hit).live dead)).trans dead
  · intro j lo hi no
    rcases Nat.lt_or_ge j (m.blocks.size+3) with lt|ge
    · exact ret.dead lo lt
    rw [size] at hi
    exact ret.preserves (done.holes_after a (by rw [temp_size]; exact ge) hi no)

theorem commit (link : Header.Linked library p) (h : Ready m s q)
    (f : Pending (temp m s q n last) mid v b q.size) (ordinary : Object.Ordinary k)
    (room : mid.blocks.size+2*q.size+4 ≤ 2^31) :
    ∃ out, Segment p (.live (commitCode k) vs mid) (.live k (.unit :: vs) out)
        (releases q.items ++ [(temp m s q n last).f.site.entry]) ∧
      Completed m out s q v (17+7*v.size+2*q.size) ∧ Ready out s v ∧
      PlanAt out q.plan (counted b q.items) := by
  obtain ⟨out,run,done,next,plan⟩ := publish (vs := vs) link h f ordinary room
  have ret := done.returning f.frontier h
  have tail := (done.expire (p := p) (vs := vs) rfl).trans (ret.normal (k := k))
  exact ⟨_,by simpa using run.trans tail,done.close f.frontier h next plan⟩

end Theseus.Library.Mini.Grow
