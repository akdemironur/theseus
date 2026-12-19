import Theseus.Library.Mini.Assign
import Theseus.Library.Mini.RemoveAPI

/-! Assignment frees exactly the destination's former dynamic footprint
and keeps every formerly borrowed donor address valid in the new owner. -/
namespace Theseus.Library.Mini.Transfer

variable {m out : Memory} {s t : Site} {q r : State} {cost : Nat}

theorem expired (target : Ready m s q) (left : Ready out s r)
    (right : Ready out t (State.empty r.plan)) (shared : r.plan = q.plan)
    (step : Reclaim m out cost (writes s t q) q.dynamic) :
    Expired m out q.dynamic := by
  intro j
  constructor
  · rintro ⟨live,dead⟩
    have occupied : Occupied m j := live
    have hit : writes s t q j := by
      apply Classical.byContradiction
      exact fun no => occupied.live ((step.same j occupied.lt no).symm.trans dead)
    rcases hit with (((obj|old)|plan)|src)
    · exact ((left.vector.occupied obj).live dead).elim
    · exact old
    · exact ((left.layout.plan.occupied (shared.symm ▸ plan)).live dead).elim
    · exact ((right.vector.occupied src).live dead).elim
  · intro old
    exact ⟨target.occupied (.inl (.inr old)),step.freed j old⟩

theorem kept (donor : Ready m t r) (shared : r.plan = q.plan)
    (apart : ∀ j, q.owns s j → ¬r.owns t j)
    (step : Reclaim m out cost (writes s t q) q.dynamic)
    {j : Nat} (own : r.dynamic j) : out.blocks[j]? = m.blocks[j]? :=
  step.same _ (donor.present (.inl (.inr own)))
    (borrowed shared apart donor.layout.distinct donor.layout.external own)

end Theseus.Library.Mini.Transfer
