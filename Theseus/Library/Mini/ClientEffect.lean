import Theseus.Library.Mini.ClientFrame

/-! An earlier frame survives growth precisely because the new dynamic
footprint is fresh and the old one is retired. A read or rollback
instead preserves every dynamic identity. -/
namespace Theseus.Library.Mini.Caller
open Logic Logic.Indexed

variable {c : Views} {g : File} {d : Owners} {z : Option Saved} {q u : State}
  {m out : Memory} {cost : Nat} {p : Program}

theorem Frame.advance (h : Frame c g d z q m) (shared : u.plan = q.plan)
    (step : Added m out cost (q.touches d.site) u.dynamic)
    (fresh : ∀ j, u.dynamic j → ¬q.dynamic j → m.blocks.size ≤ j)
    (expire : ∀ j, q.dynamic j → ¬u.dynamic j → out.blocks[j]? = some none)
    (valid : c.v.live d.site u out) (plan : c.pv.live u.plan out) :
    Frame c g d z u out := by
  have size := step.size
  have order := h.order
  have rt := c.v.runtime valid
  have outside : ∀ j, u.dynamic j → d.second.root+2 < j := by
    intro j active
    by_cases old : q.dynamic j
    · exact h.outside j old
    · have := fresh j active old; omega
  refine ⟨shared ▸ h.ids,?_,outside,valid,plan,?_,?_,?_,?_,step.dead _ h.null,?_⟩
  · rw [shared]; omega
  · rw [shared]
    exact c.lv.extend h.first (fun j lt own => step.same j lt (h.first_safe j own)) rt
  · rw [shared]
    exact c.lv.extend h.second (fun j lt own => step.same j lt (h.second_safe j own)) rt
  · intro x mem
    obtain ⟨after,away,live⟩ := h.saved x mem
    have lt := (Array.getElem?_eq_some_iff.mp live).choose
    exact ⟨after,fun own => Nat.not_le_of_gt lt (fresh _ own away),
      (step.same _ lt (h.pointer_safe mem)).trans live⟩
  · rw [shared,step.scopes,h.scopes]
  · intro j block live
    by_cases dyn : u.dynamic j
    · exact .inl (.inl (.inr dyn))
    have lt : j < m.blocks.size := by
      apply Nat.lt_of_not_ge
      intro ge
      cases (step.holes j ge (Array.getElem?_eq_some_iff.mp live).choose dyn).symm.trans live
    have atOld : m.blocks[j]? = some m.blocks[j] := Array.getElem?_eq_some_iff.mpr ⟨lt,rfl⟩
    generalize m.blocks[j] = old at atOld
    cases old with
    | none => cases (step.dead _ atOld).symm.trans live
    | some b =>
      rcases h.cover _ _ atOld with ((site|dynamic)|plan)|rest
      · exact .inl (.inl (.inl site))
      · cases (expire _ dynamic dyn).symm.trans live
      · exact .inl (.inr (shared ▸ plan))
      · exact .inr rest

theorem Frame.grown (h : Frame c g d z q m) (step : Grow.Completed m out d.site q u cost)
    (valid : c.v.live d.site u out) (plan : c.pv.live u.plan out) :
    Frame c g d z u out :=
  h.advance step.shared step.effect (fun j own _ => step.fresh j own)
    (fun j own _ => ((step.expired j).mpr own).2) valid plan

theorem Frame.change (h : Frame c g d z q m) (step : Changes m out cost q.plan.owns)
    (valid : c.v.live d.site q out) (plan : c.pv.live q.plan out) :
    Frame c g d z q out :=
  h.advance rfl (.changes (step.widen (fun _ owned => .inr owned)))
    (fun _ own ne => (ne own).elim) (fun _ own ne => (ne own).elim) valid plan

theorem Frame.observed (h : Frame c g d z q m) (step : Changes m out cost (fun _ => False))
    (valid : c.v.live d.site q out) : Frame c g d z q out :=
  h.change (step.widen (fun _ bad => bad.elim)) valid
    (c.pv.extend h.plan (fun j lt _ => step.same j lt id) (c.v.runtime valid))

theorem Frame.charged (h : Frame c g d z q m) (spec : Spec p c)
    (step : Changes m out cost q.plan.owns) (plan : c.pv.live q.plan out) :
    Frame c g d z q out :=
  h.change step (spec.shared.restore h.valid plan
    (fun j lt own => step.same j lt (spec.shared.disjoint h.valid j own))) plan

end Theseus.Library.Mini.Caller
