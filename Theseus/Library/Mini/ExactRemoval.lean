import Theseus.Library.Mini.Clear

/-! For both removal methods every disappearance is accounted for.
Original blocks of the capacity table, vector and shared plan stay
live even when every element has been removed. -/
namespace Theseus.Library.Mini

variable {s : Site} {q next : State} {m out : Memory} {phase : Phase}
  {cost j : Nat} {expired : Nat → Prop} {x : Item}

theorem Reclaimed.exact (before : Ready m s q phase) (after : Ready out s next phase)
    (step : Reclaim m out cost (q.touches s) expired)
    (split : ∀ j, q.touches s j ↔ next.touches s j ∨ expired j) :
    (Occupied m j ∧ out.blocks[j]? = some none) ↔ expired j := by
  constructor
  · rintro ⟨live,dead⟩
    have hit : q.touches s j := by
      apply Classical.byContradiction
      exact fun no => live.live ((step.same j live.lt no).symm.trans dead)
    exact ((split j).mp hit).resolve_left (fun kept => (after.occupied kept).live dead)
  · intro old
    exact ⟨before.occupied ((split j).mpr (.inr old)),step.freed j old⟩

theorem State.touches_cleared : q.touches s j ↔ q.cleared.touches s j ∨ inside q.items j := by
  constructor
  · rintro ((obj|table|elem)|plan)
    · exact .inl (.inl (.inl obj))
    · exact .inl (.inl (.inr (.inl table)))
    · exact .inr elem
    · exact .inl (.inr plan)
  · exact fun h => h.elim State.cleared_subset (fun elem => .inl (.inr (.inr elem)))

theorem Ready.clear_exact (h : Ready m s q phase) (next : Ready out s q.cleared phase)
    (step : Reclaim m out cost (q.touches s) (inside q.items)) :
    (Occupied m j ∧ out.blocks[j]? = some none) ↔ inside q.items j :=
  Reclaimed.exact h next step (fun _ => State.touches_cleared)

theorem Ready.pop_exact (h : Ready m s (q.push x) phase) (next : Ready out s q phase)
    (step : Reclaim m out cost ((q.push x).touches s) x.owns) :
    (Occupied m j ∧ out.blocks[j]? = some none) ↔ x.owns j :=
  Reclaimed.exact h next step (fun _ => State.touches_push)

end Theseus.Library.Mini
