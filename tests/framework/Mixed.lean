import Theseus.Applications.Mixed.Link
import Theseus.Applications.Mixed.Witness

/-! Combine both directions only here. The two source files have the
opposite declaration order. Each other's score is a false observation. -/
open Theseus Theseus.Library Theseus.Applications.Mixed

example (o : Outcome) : OutcomeOf IntList.withValue o ↔ o = .normal 41 :=
  ⟨waitingVerified.only, fun h => h.symm ▸ waitingReachable⟩

example (o : Outcome) : OutcomeOf Unique.withValue o ↔ o = .normal 42 :=
  ⟨tokenVerified.only, fun h => h.symm ▸ tokenReachable⟩

example : ¬ Logic.VerifiedMain IntList.withValue (· = 42) (fun _ => False) := by
  intro bad
  cases bad.only waitingReachable

example : ¬ Logic.VerifiedMain Unique.withValue (· = 41) (fun _ => False) := by
  intro bad
  cases bad.only tokenReachable
