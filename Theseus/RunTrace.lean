import Theseus.Run
import Theseus.RollbackTrace

namespace Theseus.RollbackTrace

variable {p : Program} {mode : Policy} {s t u : State} {v w : List Event} {o : Outcome}

/-- No execution is lost by annotating the actual relation with observations. -/
theorem reaches_iff : Reaches p mode s t ↔ ∃ w, Walk p mode s w t := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨_, .refl⟩
    | cons h _ ih => obtain ⟨_, tail⟩ := ih; exact ⟨_, .cons h tail⟩
  · rintro ⟨_, walk⟩; exact walk.reaches

/-- The same fixed witness also belongs to the unrestricted relation. -/
theorem Walk.weaken (h : Walk p .fixed s w t) : Walk p mode s w t := by
  induction h with
  | refl => exact .refl
  | cons h _ ih =>
    obtain ⟨_, hs⟩ := step_complete h
    exact .cons (step_sound hs) ih

/-- A completed fixed run constrains *every* finite execution prefix,
even one stopped partway through a user destructor. -/
theorem Walk.cut (whole : Walk p .fixed s w u) (fin : Final u o)
    (part : Walk p .fixed s v t) :
    ∃ rest, w = v ++ rest ∧ Walk p .fixed t rest u := by
  induction part generalizing w with
  | refl => exact ⟨_, rfl, whole⟩
  | cons h _ ih =>
    cases whole with
    | refl => exact (final_no_step fin h).elim
    | cons g tail =>
      cases fixed_deterministic h g
      obtain ⟨rest, rfl, path⟩ := ih tail
      exact ⟨rest, (List.append_assoc ..).symm, path⟩

theorem Walk.unique (whole : Walk p .fixed s w (.final o))
    (other : Walk p .fixed s v (.final a)) : v = w ∧ a = o := by
  obtain ⟨_, eq, tail⟩ := whole.cut .done other
  cases tail with
  | refl => exact ⟨by simpa using eq.symm, rfl⟩
  | cons h _ => cases h

/-- Run the ordinary interpreter with an observer. Neither its control
nor its store depends on the observer or on a predicted cleanup word. -/
def record (p : Program) : Nat → State → Option (List Event × Outcome)
  | _, .final a => some ([], a)
  | 0, .live .. => none
  | fuel + 1, s => (step p s).bind fun (_, t) =>
      (record p fuel t).bind fun (w, o) => some (observe s t ++ w, o)

theorem record_sound (h : record p fuel s = some (w, o)) :
    Walk p mode s w (.final o) := by
  induction fuel generalizing s w with
  | zero =>
    cases s with
    | final => cases h; exact .refl
    | live => contradiction
  | succ n ih =>
    cases s with
    | final => cases h; exact .refl
    | live =>
      simp only [record, Option.bind_eq_some_iff] at h
      obtain ⟨⟨_, t⟩, hs, ⟨v, b⟩, ht, eq⟩ := h
      cases eq
      exact .cons (step_sound hs) (ih ht)

theorem Walk.record_complete (h : Walk p .fixed s w t) (fin : Final t o) :
    ∃ n, ∀ fuel, n ≤ fuel → record p fuel s = some (w, o) := by
  induction h with
  | refl => cases fin; exact ⟨0, fun n _ => by cases n <;> rfl⟩
  | @cons start _ _ _ h _ ih =>
    obtain ⟨_, hs⟩ := step_complete h
    obtain ⟨n, hn⟩ := ih fin
    refine ⟨n + 1, ?_⟩
    intro fuel enough
    cases fuel with
    | zero => contradiction
    | succ f =>
      cases start
      all_goals first | contradiction | simp only [record, hs, Option.bind_some,
        hn f (Nat.le_of_succ_le_succ enough)]

theorem record_iff : (∃ fuel, record p fuel s = some (w, o)) ↔ Walk p .fixed s w (.final o) := by
  constructor
  · rintro ⟨_, h⟩; exact record_sound h
  · intro h; obtain ⟨n, hn⟩ := h.record_complete .done; exact ⟨n, hn n (Nat.le_refl _)⟩

end Theseus.RollbackTrace
