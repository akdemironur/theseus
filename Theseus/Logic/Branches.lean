import Theseus.Logic.Contracts

namespace Theseus.Logic
open RollbackTrace
open CoreLife (outgoing mem_outgoing)

/-- Elimination interface for open subproofs with distinct continuation states. -/
inductive Branches (p : Program) : State → (List Event → State → Prop) → Prop where
  | done : Q [] s → Branches p s Q
  | next : (∀ u, Step p .all (.live k vs m) u →
      Branches p u (fun w t => Q (observe (.live k vs m) u ++ w) t)) →
      Branches p (.live k vs m) Q

variable {p : Program} {s t : State} {w : List Event} {Q : List Event → State → Prop}
  {k : Code} {vs : Stack} {m : Memory}

theorem Segment.cont (h : Segment p s t w)
    (rest : Branches p t (fun v u => Q (w ++ v) u)) : Branches p s Q := by
  induction h generalizing Q with
  | refl => exact rest
  | next ho _ ih =>
    apply Branches.next
    intro u hu
    rw [ho u hu]
    apply ih u hu
    simpa only [List.append_assoc] using rest

theorem Segment.close (h : Segment p s t w) (post : Q w t) : Branches p s Q :=
  h.cont (.done (by simpa))

theorem Branches.split (h : outgoing p (.live k vs m) = xs)
    (obs : ∀ u ∈ xs, observe (.live k vs m) u = [])
    (cases : ∀ u ∈ xs, Branches p u Q) : Branches p (.live k vs m) Q := by
  apply next
  intro y hy
  have mem := mem_outgoing.mpr hy
  rw [h] at mem
  rw [obs y mem]
  exact cases y mem

end Theseus.Logic
