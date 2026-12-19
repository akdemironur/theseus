import Theseus.Library.Mini.GrowUnwind
import Theseus.Library.Mini.GrowModel

/-! Roll the copy failure all the way back to the caller. The original
blocks and item identities survive. The plan carries exactly the charges
and destructor records for the completed prefix. -/
namespace Theseus.Library.Mini.Grow
open Logic Logic.Indexed

variable {m mid out : Memory} {s : Site} {q v : State}
  {p : Program} {k rest : Code} {vs : Stack} {n j d : Nat} {last : Addr} {b : Budget} {code : Int}

theorem refused_rollback (h : Ready m s q) (budget : PlanAt m q.plan b) (n : Nat) (last : Addr) :
    RolledBack m (refused m s q n last) q.plan 12 (m.blocks.size+11) 71 ∧
    Ready (refused m s q n last) s q ∧ PlanAt (refused m s q n last) q.plan b := by
  obtain ⟨sc,sz,error,holes,old,post,plan⟩ := refused_post h budget n last
  refine ⟨⟨⟨sc,sz,?_,fun j lt _ => old j lt,?_⟩,by omega,error⟩,post,plan⟩
  · exact fun j dead => (old j (Array.getElem?_eq_some_iff.mp dead).choose).trans dead
  · intro j lo hi ne
    exact holes j lo (by omega)

theorem Dropped.rollback (gone : Dropped (temp m s q n last) mid out s q v b code)
    (a : Frontier (temp m s q n last) mid v d) (h : Ready m s q) :
    let final := close m (afterScope (temp m s q n last) out)
    RolledBack m final q.plan (16+9*v.size+d) mid.blocks.size code ∧
    Ready final s q ∧ PlanAt final q.plan (counted b v.items) := by
  intro final
  have sz := a.size
  rw [temp_size] at sz
  have ret := gone.returning a h
  have cost : final.blocks.size = m.blocks.size+(16+9*v.size+d) := by
    rw [show final.blocks.size = out.blocks.size from close_size,gone.size]
    omega
  have same (j : Nat) (lt : j < m.blocks.size) (no : ¬q.plan.owns j) :
      final.blocks[j]? = m.blocks[j]? :=
    close_kept (s := s) (n := n) (last := last) lt
      (gone.earlier a (by rw [temp_size]; omega) no)
  have charged : PlanAt final q.plan (counted b v.items) :=
    close_plan (gone.budget.leaveBlock (m := frame m s n last) (runtime h.runtime)) h.runtime
      (fun _ lo _ hit => Nat.not_lt_of_ge lo (h.present (.inr hit)))
  have old := h.replan charged.layout (fun _ hit lt => same _ lt (h.layout.external _ hit))
  refine ⟨⟨⟨rfl,cost,?_,same,?_⟩,by omega,?_⟩,old,charged⟩
  · intro j dead
    exact (same j (Array.getElem?_eq_some_iff.mp dead).choose
      (fun pl => (h.occupied (.inr pl)).live dead)).trans dead
  · intro j lo hi ne
    rcases Nat.lt_or_ge j (m.blocks.size+3) with lt|ge
    · exact ret.dead lo lt
    exact ret.preserves (gone.holes a (by rw [temp_size]; exact ge)
      (by rwa [show final.blocks.size = out.blocks.size from close_size] at hi) ne)
  · exact (close_other (j := mid.blocks.size) (.inr (by omega))).trans gone.exception

theorem unwind (link : Header.Linked library p) (h : Ready m s q)
    (a : Frontier (temp m s q n last) mid v d)
    (f : Copy.Frame mid s q (temp m s q n last).f.site v (idx (temp m s q n last)) b)
    (room : mid.blocks.size+1+2*v.size+2 ≤ 2^31)
    (target : nextUnwind (Catch.object mid.blocks.size) rest =
      .cleanup [.leave] (.endCall growName .void :: k)) (code : Int) :
    let ex := Catch.object mid.blocks.size
    let events := (temp m s q n last).f.site.entry :: releases v.items
    ∃ out, Segment p (.live (.propagate ex :: rest) vs (Copy.raised mid code))
        (.live (.propagate ex :: k) vs out) events ∧
      RolledBack m out q.plan (16+9*v.size+d) mid.blocks.size code ∧
      Ready out s q ∧ PlanAt out q.plan (counted b v.items) ∧ events.Nodup ∧
      (∀ j, v.owns (temp m s q n last).f.site j → out.blocks[j]? = some none) := by
  obtain ⟨out,run,gone⟩ := f.unwindFrom (vs := vs) link room target (a.scope rfl) code
  change Dropped (temp m s q n last) mid out s q v b code at gone
  obtain ⟨post,old,budget⟩ := gone.rollback a h
  have finish := gone.exit (p := p) (k := k) (vs := vs) a h
  exact ⟨_,by simpa using run.trans finish,post,old,budget,gone.once,
    fun j hit => (gone.returning a h).preserves (gone.effect.freed j hit)⟩

end Theseus.Library.Mini.Grow
