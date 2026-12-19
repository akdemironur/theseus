import Theseus.Library.Mini.LocalTracked
import Theseus.Library.Mini.TrackedDelete

/-! An automatic object follows the same destructor and end-of-lifetime
steps as a heap-allocated element, starting directly at the lexical action. -/
namespace Theseus.Library.Mini.LocalTracked
open Logic Logic.Indexed

variable {p : Program} {m : Memory} {q : Plan} {b : Budget} {x : Item}
  {k : Code} {vs : Stack} {id : String}

theorem destroy (link : Header.Linked library p) (h : LocalItem m q x id) (plan : PlanAt m q b)
    (apart : ∀ j, x.owns j → ¬q.owns j) (legal : b.Legal) (room : m.blocks.size+1 ≤ 2^31) :
    ∃ out, Segment p (.live (.destroy trackedDtorName (.loc x.loc) :: k) vs m)
        (.live k vs out) [.entered ⟨x.loc,0,trackedDtorName⟩] ∧
      PlanAt out q b.record ∧ out.scopes = m.scopes ∧ out.blocks.size = m.blocks.size+1 ∧
      out.blocks[m.blocks.size]? = some none ∧ (∀ j, x.owns j → out.blocks[j]? = some none) ∧
      (∀ j, j < m.blocks.size → ¬x.owns j → ¬q.owns j → out.blocks[j]? = m.blocks[j]?) :=
  ⟨_,Tracked.destroy_record link h.members h.direct rfl rfl
      ⟨by simp [Item.localHeader],rfl,rfl,rfl,rfl⟩ plan apart legal room,
    Tracked.disposal h.members plan apart (x.localHeader id .live)⟩

end Theseus.Library.Mini.LocalTracked
