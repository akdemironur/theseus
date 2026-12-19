import Theseus.Library.Mini.Removal

/-! Transfers affect the destination footprint and the donor object.
The donor's table and elements keep both their identities and bytes. -/
namespace Theseus.Library.Mini.Transfer

def writes (s t : Site) (q : State) (j : Nat) := q.touches s j ∨ t.owns j

theorem borrowed {q r : State} {s t : Site} {j : Nat} (shared : r.plan = q.plan)
    (apart : ∀ j, q.owns s j → ¬r.owns t j) (obj : ∀ j, t.owns j → ¬r.dynamic j)
    (external : ∀ j, r.owns t j → ¬r.plan.owns j) (dyn : r.dynamic j) :
    ¬writes s t q j := by
  rintro ((old|plan)|donor)
  · exact apart j old (.inr dyn)
  · exact external j (.inr dyn) (shared.symm ▸ plan)
  · exact obj j donor dyn

theorem movedFrom {r : State} {t : Site} {j : Nat}
    (own : (State.empty r.plan).touches t j) : r.touches t j := by
  rcases own with ((member | ⟨nz,_⟩ | ⟨_,mem,_⟩) | plan)
  · exact .inl (.inl member)
  · exact (nz rfl).elim
  · cases mem
  · exact .inr plan

theorem before {q r : State} {s t : Site} {j : Nat} (shared : r.plan = q.plan)
    (own : r.touches s j) : q.touches s j ∨ r.touches t j := by
  rcases own with ((member|dyn)|plan)
  · exact .inl (.inl (.inl member))
  · exact .inr (.inl (.inr dyn))
  · exact .inl (.inr (shared ▸ plan))

end Theseus.Library.Mini.Transfer
