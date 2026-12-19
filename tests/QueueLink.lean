import Theseus.Library.Queue.Results
import Theseus.Library.Queue.History

open Theseus Theseus.Library.Queue Theseus.Logic

example : Spec clientA concrete := implementation linkA
example : Spec clientB concrete := implementation linkB

example : OutcomeOf clientA (.normal 0) := witnessA
example : OutcomeOf clientB (.normal 20) := witnessB

-- Branch 5 in A rejects an incorrect full-push success.
example : ¬ OutcomeOf clientA (.normal 5) := by
  rw [exactA]
  intro e
  exact (by decide : (5 : Int) ≠ 0) (Outcome.normal.inj e)

-- Predicting newest-first order for the second pop in B is false.
example : ¬ VerifiedMain clientB (· = 30) (fun _ => False) := wrongB
