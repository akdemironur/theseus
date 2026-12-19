import Theseus.Library.Mini.HistoryRules
import Theseus.Library.Mini.PushRules
import Theseus.Library.Mini.ReserveRules
import Theseus.Library.Mini.RelocateRules
import Theseus.Library.Mini.RemoveRules

/-! Discharge the history interface once for every caller linked to
the header. Method bodies do not enter the open history proof. -/
namespace Theseus.Library.Mini

theorem Layout.bound {m : Memory} {s : Site} {q : State} {j : Nat} (live : Layout m s q)
    (hit : q.touches s j) : j < m.blocks.size := by
  rcases hit with ((site|table|item)|plan)
  · obtain ⟨_,last⟩ := live.vector.capacity
    have endAt := (Array.getElem?_eq_some_iff.mp last).choose
    simp only [Site.capacity] at endAt
    exact Nat.lt_of_le_of_lt site.2 endAt
  · obtain ⟨nz,rfl⟩ := table
    obtain ⟨_,_,present,_⟩ := live.table nz
    exact (Array.getElem?_eq_some_iff.mp present).choose
  · obtain ⟨x,mem,owned⟩ := item
    obtain ⟨_,last⟩ := (live.items _ mem).plan
    exact Nat.lt_of_le_of_lt owned.2 (Array.getElem?_eq_some_iff.mp last).choose
  · exact (live.plan.occupied plan).lt

theorem History.implementation {p : Program} (link : Header.Linked library p) :
    History.Spec p concrete concretePlan Tracked.Members :=
  ⟨Layout.bound, observers link, Push.implementation link, Reserve.implementation link,
   Relocate.implementation link, removals link⟩

end Theseus.Library.Mini
