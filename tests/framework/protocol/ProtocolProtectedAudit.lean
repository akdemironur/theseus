import ProtocolProtectedCompare
import ProtocolControls
import ProtocolEqualLink
import tests.framework.AuditParts

namespace ProtocolCheck.ProtectedAudit
open Lean Theseus Tests Framework Library Library.Concurrent ProtectedCompare

variable {O A X : Type} {p : Program} {c : Source O A} {d : Model O A X}
    {s : Pool O A} {x y : X} {op : O} {t : Bool} {v w : Value}
    {out m : Memory} {a answer : A} {z saved : Int}

/-- A fresh lock event cannot publish even a zero-cost operation. -/
theorem noEarly (prior : Trace c d s.workers s.log x) (t : Bool) (u : State) (a : A) :
    (s.acquire t u).workers = s.workers ∧
    (Protocol.replay c d (s.acquire t u).log).current = x ∧
    (s.acquire t u).log ≠ s.log ++ [.commit t (s.workers t).seq a] := by
  refine ⟨rfl,(Protocol.agree prior).model,?_⟩
  intro bad
  simpa [Pool.acquire] using congrArg List.length bad

/-- Once the scheduler sees the return boundary, the predicted value,
    memory, answer and output must agree with the actual observation.
    For an immediate response the bill is unchanged after publication. -/
theorem atRelease (rate : O → Nat) (prior : Trace c d s.workers s.log x)
    (loan : Loan p c.toInterface d x s t op v out a z y)
    (cur : s.current = .live [] [w] m) (obs : c.observe t op w m = some (answer,saved)) :
    w = v ∧ m = out ∧ answer = a ∧ saved = z ∧
    Protocol.bill c d rate (s.release t m answer saved).log =
      Protocol.bill c d rate s.log + rate op ∧
    Protocol.bill c d rate ((s.release t m answer saved).ret t answer).log =
      Protocol.bill c d rate (s.release t m answer saved).log := by
  have stop := loan.path
  rw [cur] at stop
  obtain ⟨_,same,rfl⟩ := boundary stop
  cases List.cons.inj same |>.1
  cases Option.some.inj (obs.symm.trans loan.result)
  refine ⟨rfl,rfl,rfl,rfl,Protocol.bill_commit prior loan.waiting,?_⟩
  have released := prior.commit loan.waiting loan.effect
  exact Protocol.bill_cons released (.ret t _ _)

#print axioms noEarly
#print axioms atRelease

set_option maxHeartbeats 20000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let schedules := [`Theseus.Library.Concurrent.FIFO.Witness, `Theseus.Applications.Protected.Witness,
    `ProtocolCheck.Reached, `ProtocolCheck.Equal, `ProtocolCheck.Examples, `ProtocolCheck.Controls,
    `ProtocolCheck.ProtectedAudit, ``initial_sound]
  let cell := [``Scalar.plan, ``Scalar.client, ``Scalar.method, ``Applications.Protected.verify,
    ``Applications.Protected.implementation, ``Applications.Protected.linked, ``Cell.entry]
  let fifo := [``QueueCheck.plan, ``QueueCheck.client, ``QueueCheck.method, ``FIFO.verify,
    ``Applications.Bounded.certified, ``FIFO.entry, ``FIFO.pop_observe, ``FIFO.push_observe]
  let links := [``Applications.Protected.implementation, ``Applications.Bounded.certified,
    ``Scalar.plan, ``QueueCheck.plan]
  let old := [``Verified.wp, ``Invariant.run, ``Invariant.step, ``acquire, ``access, ``release,
    ``Mutex.localStep, ``Invariant.allocate]
  let derived := [``Protocol.Plan.wp, ``Protocol.Plan.run, ``Protocol.Plan.step, ``Protocol.lock,
    ``Protocol.instruction, ``Protocol.unlock, ``Protocol.localChange, ``Protocol.initialPool,
    ``Protocol.erase, ``Protocol.issue, ``Protocol.Counters.infer, ``Protocol.Counters.Law.sound,
    ``Protocol.Counters.generated, ``Protocol.Counters.inventory]
  let shared := [``keep, ``Resources.split, ``Resources.combine, ``Model.room.enter,
    ``Model.room.charge, ``Loan, ``boundary, ``onward, ``Trace.commit, ``Protocol.Priced,
    ``Implements, ``Verified, ``Protocol.agree, ``Protocol.track, ``Protocol.balance,
    ``Protocol.bill_commit, ``paid, ``cwp_sound, ``Path.raceFree]
  -- The two open clients consume implementation contracts.
  checkPass env [``Scalar.client] (links ++ schedules ++ old ++ derived)
    [``Scalar.method, ``Applications.Protected.verify, ``Applications.Protected.method, ``Cell.Spec]
  checkPass env [``QueueCheck.client] (links ++ schedules ++ old ++ derived)
    [``QueueCheck.method, ``FIFO.verify, ``FIFO.pop_observe, ``FIFO.push_observe,
     ``Logic.Indexed.agreement, ``Queue.CertifiedSpec]
  -- The invariant proofs are parametric in the application and the extra frame.
  checkPass env [``explicitFrame] (links ++ schedules ++ derived)
    [``Invariant.allocate, ``Invariant.step, ``keep, ``Resources.split, ``Resources.combine]
  checkPass env [``generatedFrame] (links ++ schedules ++ old)
    [``Protocol.initialPool, ``Protocol.Plan.step, ``keep, ``Resources.split, ``Resources.combine]
  -- Each concrete root must reach its own link and the actual WP, release
  -- and race proofs. No endpoint can stand in for the opposite arm.
  for (direct,auto,need,other) in [(``explicitCell,``generatedCell,cell,fifo),
                                  (``explicitFifo,``generatedFifo,fifo,cell)] do
    checkPass env [direct] (schedules ++ other ++ derived ++ [``generated])
      (need ++ shared ++ old ++ [``explicit, ``explicitFrame, ``Protocol.Priced.implements,
        ``manualLedger, ``Compare.explicit])
    checkPass env [auto] (schedules ++ other ++ old ++ [``explicit, ``Compare.explicit])
      (need ++ shared ++ derived ++ [``generated, ``generatedFrame, ``Protocol.Plan.all])
  -- Negative controls and reachability have separate roots.
  checkPass env [``noEarly, ``atRelease, ``Controls.otherLocked, ``Controls.preserveOuter,
    ``Controls.noOldPayload, ``Controls.wrongOutput, ``Controls.noReturnCharge] links
    [``Protocol.agree, ``boundary, ``Protocol.bill_commit, ``Resources.combine, ``FIFO.pop_observe]
  checkPass env [``Reached.holding, ``Reached.scalar] [`Theseus.Library.Concurrent.FIFO.Witness]
    [``Applications.Protected.Witness.blocked, ``Applications.Protected.Witness.reaches]
  checkPass env [``Equal.twoPushes, ``Reached.failedFirst, ``Reached.reversedOnMachine]
    [`Theseus.Applications.Protected.Witness]
    [``FIFO.Witness.one, ``FIFO.Witness.zero, ``FIFO.Witness.delayed, ``Protocol.distinctReturns]
  checkParts env [`ProtocolProtectedCompare] schedules
    [``explicitCell, ``generatedCell, ``explicitFifo, ``generatedFifo]

end ProtocolCheck.ProtectedAudit
