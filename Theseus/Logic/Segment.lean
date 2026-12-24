import Theseus.Successors
import Theseus.RollbackTrace

namespace Theseus.Logic
open RollbackTrace
open CoreLife (outgoing mem_outgoing)

/-- An open proof over one-instruction rules. Each branch must hand the
very same machine and observation word to the continuation. -/
inductive Segment (p : Program) : State → State → List Event → Prop where
  | refl : Segment p s s []
  | next : (∀ u, Step p .all (.live k vs m) u → observe (.live k vs m) u = w) →
      (∀ u, Step p .all (.live k vs m) u → Segment p u t v) →
      Segment p (.live k vs m) t (w ++ v)

abbrev To (p : Program) (s t : State) := Segment p s t []

variable {p : Program} {s t u : State} {v w : List Event} {k : Code} {vs : Stack} {m : Memory}

theorem Segment.trans (h : Segment p s t v) (h' : Segment p t u w) :
    Segment p s u (v ++ w) := by
  induction h with
  | refl => exact h'
  | next hs _ ih =>
    rw [List.append_assoc]
    exact .next hs (fun y hy => ih y hy h')

theorem Segment.one (h : outgoing p (.live k vs m) = [t])
    (obs : observe (.live k vs m) t = w) : Segment p (.live k vs m) t w := by
  have hy : ∀ y, Step p .all (.live k vs m) y → y = t := by
    intro y hstep
    simpa [h] using mem_outgoing.mpr hstep
  simpa using Segment.next (w := w) (v := []) (p := p) (k := k) (vs := vs) (m := m) (t := t)
    (fun y hstep => by rw [hy y hstep, obs]) (fun y hstep => by rw [hy y hstep]; exact .refl)

theorem To.step (h : outgoing p (.live k vs m) = [u])
    (obs : observe (.live k vs m) u = []) (tail : To p u t) : To p (.live k vs m) t :=
  (Segment.one h obs).trans tail

theorem To.fork (h : outgoing p (.live k vs m) = [s,u])
    (hs : observe (.live k vs m) s = []) (hu : observe (.live k vs m) u = [])
    (a : To p s t) (b : To p u t) : To p (.live k vs m) t := by
  have hy : ∀ y, Step p .all (.live k vs m) y → y = s ∨ y = u := by
    intro y hstep
    simpa [h] using mem_outgoing.mpr hstep
  apply Segment.next (w := []) (v := [])
  · intro y hstep
    rcases hy y hstep with rfl | rfl <;> assumption
  · intro y hstep
    rcases hy y hstep with rfl | rfl <;> assumption

end Theseus.Logic
