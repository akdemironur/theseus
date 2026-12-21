import OwnedProgram

namespace TransferCheck
open Theseus AllocationTrace Library.Unique

/-- Finite cover induction also excludes an infinite operational execution.
    The complete derivation is consumed instead of a trace prefix bound. -/
theorem Cover.Tree.finite {p : Program} {test : Cover.Test} {s : State} {seen : List Event}
    (full : Cover.Tree p test s seen) (path : Nat → State)
    (start : path 0 = s) (next : ∀ n, Step p .all (path n) (path (n+1))) : False := by
  induction full generalizing path with
  | done =>
    have go := next 0
    rw [start] at go
    cases go
  | live _ _ ih =>
    have go := next 0
    rw [start] at go
    exact ih _ go (fun i => path (i+1)) rfl (fun i => next (i+1))

theorem terminates (path : Nat → State) (begins : path 0 = initial programA) :
    ¬ (∀ n, Step programA .all (path n) (path (n+1))) :=
  closed.finite path begins

theorem noCutoff {p : Program} {test : Cover.Test} {k : Code} {vs : Stack} {m : Memory}
    {seen : List Event} : Cover.build p test 0 (.live k vs m) seen = false := rfl

#print axioms Cover.Tree.finite
#print axioms terminates
#print axioms noCutoff
end TransferCheck
