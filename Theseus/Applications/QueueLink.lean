import Theseus.Applications.QueueAPI
import Theseus.Library.Queue.ClientA
import Theseus.Library.Queue.ClientB
import Theseus.Library.Queue.Links

namespace Theseus.Applications.Bounded
open Library.Queue Logic

theorem verifiedA : VerifiedMain clientA (· = 0) (fun _ => False) :=
  ClientA.caller rfl (implementation linkA)

theorem verifiedB : VerifiedMain clientB (· = 20) (fun _ => False) :=
  ClientB.caller rfl (implementation linkB)

def Safe (p : Program) (answer : Int) : Prop :=
  ∀ s, Reaches p .all (initial p) s →
    match s with
    | .live .. => ∃ t, Step p .all s t
    | .final (.normal z) => z = answer
    | .final (.terminated _) | .final (.fault _) => False

private theorem prefixes {p : Program} {answer : Int}
    (proof : VerifiedMain p (· = answer) (fun _ => False)) : Safe p answer := by
  intro s path
  have h := adequacy proof s path
  cases s with
  | live => exact h
  | final o => cases o <;> exact h

theorem safeA : Safe clientA 0 := prefixes verifiedA
theorem safeB : Safe clientB 20 := prefixes verifiedB

end Theseus.Applications.Bounded
