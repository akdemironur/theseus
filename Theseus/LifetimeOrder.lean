import Theseus.LifetimePath
import Theseus.RunTrace

namespace Theseus.Lifetime
open RollbackTrace

variable {p : Program} {s t u : State} {mode : Policy} {good : State → Prop}
  {v w : List Event} {o : Outcome}

theorem Single.fixed (d : Single s) (h : Step p mode s t) : Step p .fixed s t := by
  cases h
  case missPublication => contradiction
  case scalarNext => contradiction
  case scalarOrder region _ => simp [Single, single, region.1] at d
  case onePastEq he _ => rcases he with rfl | rfl <;> contradiction
  case rightFirst rev => simp [Single, single, rev] at d
  case interleave ht _ | nestedOrder ht _ _ _ =>
    simp only [Single, single, Bool.not_eq_true'] at d
    simp [callTree?, guard, d] at ht; contradiction
  case callOrder order =>
    simp [Single, single] at d
    have perm := order.1
    rw [d] at perm
    simp at perm
    subst_vars
    exact .call
  case ctorOrder _ perm =>
    simp [Single, single] at d
    rw [d] at perm
    simp at perm
    subst_vars
    exact .construct
  all_goals constructor! <;> assumption

theorem Path.after (h : Path p good s w (.final o)) (pre : Walk p mode s v t) :
    ∃ rest, w = v ++ rest ∧ Path p good t rest (.final o) := by
  induction pre generalizing w with
  | refl => exact ⟨_, rfl, h⟩
  | cons edge _ ih =>
    cases h with
    | refl => cases edge
    | cons _ st d more =>
      cases fixed_deterministic st (d.fixed edge)
      obtain ⟨_, rfl, tail⟩ := ih more
      exact ⟨_, (List.append_assoc ..).symm, tail⟩

theorem Path.terminates (h : Path p good s w (.final o)) :
    Acc (fun t s => Step p mode s t) s := by
  generalize eq : State.final o = u at h
  induction h with
  | refl => cases eq; exact .intro _ (by intro _ st; cases st)
  | cons _ st d _ ih =>
    exact .intro _ fun _ step => fixed_deterministic st (d.fixed step) ▸ ih eq

end Theseus.Lifetime
