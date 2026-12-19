import Theseus.Library.Concurrent.FifoWitnessControl

open Theseus Theseus.Library.Concurrent
open Theseus.Library.Concurrent.FIFO.Witness

-- Both outcomes start at the imported main and reach the observation
-- after join. There is no constraint on which worker first acquires.
example : ∃ h k a b,
    Path program FIFO.parallel (.boot (initial program)) (.finish h a (.final (.normal 0))) ∧
    Path program FIFO.parallel (.boot (initial program)) (.finish k b (.final (.normal 1))) ∧
    observed h ≠ observed k := by
  obtain ⟨a,zeroRun⟩ := FIFO.Witness.zero
  obtain ⟨b,oneRun⟩ := one
  exact ⟨zeroLog,oneLog,a,b,zeroRun,oneRun,Ne.symm different.1⟩

-- The same final size permits another public history in which the
-- original push is outstanding at the point of a successful pop.
example : ∃ es, Path program FIFO.parallel (.boot (initial program))
    (.finish delayedLog es (.final (.normal 1))) ∧ observed delayedLog ≠ observed oneLog := by
  obtain ⟨es,run⟩ := delayed
  exact ⟨es,run,Ne.symm different.2.1⟩

example (xs : List Int) : ¬ History.Linearizes 1
    ((observed oneLog).set 5 (.ret ⟨1,0⟩ (.popped false 10))) [] xs :=
  reject_changed xs

-- A cutoff and a schedule that omits all workers each prevent
-- a successful result.
example : (Scheduler.run program FIFO.parallel .all FIFO.checkedOutput 0 []).isNone := by decide
example : (FIFO.fixed FIFO.parallel []).isNone := by decide +kernel

example {p : Program} {s u : State} (mode : Policy) :
    (∃ t ∈ Scheduler.next p mode s, t.val = u) ↔ Step p mode s u := Scheduler.next_iff
