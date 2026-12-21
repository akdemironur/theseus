import ProtocolCompressed
import ProtocolPrefixAudit
import ProtocolProtectedAudit

/-! Reattach the independently chosen machine paths. No proof of a
    method or its price depends on a decoded event sequence. -/
namespace ProtocolCheck.Compressed
open Lean Theseus Tests Framework Library Library.Concurrent
open Theseus.Framework.Protocol Schedule ProtectedCompare

variable {O A X : Type} {c : Source O A} {d : Model O A X}
    {h : Log O A} {ids : List Bool} {price : Nat} {rate : O → Nat}
    {p : Program} {r : Resources X} {Q : Log O A → Int → Prop} {n : Int}

def Evidence (p : Program) (c : Source O A) (d : Model O A X) (Q : Log O A → Int → Prop)
    (ids : List Bool) (n : Int) (rate : O → Nat) (price supplied recovered : Nat) : Prop :=
  ∃ h es, read c d ids = some h ∧
    Path p c (.boot (initial p)) (.finish h es (.final (.normal n))) ∧
    Safe p c d Q (.finish h es (.final (.normal n))) ∧ ¬Race.DataRace es ∧
    bill c d rate h = price ∧ input h = supplied ∧ full h - input h = recovered

theorem link (cert : Certificate p c d r Q rate price)
    (provided : read c d ids = some h)
    (path : ∃ es, Path p c (.boot (initial p)) (.finish h es (.final (.normal n)))) :
    Evidence p c d Q ids n rate price (3 * Counters.count c) (10 * Counters.count c) := by
  obtain ⟨es,run⟩ := path
  obtain ⟨safe,race,seen,size,_,rest⟩ := client cert.verified run
  have same := (exactRead.mp provided).1
  rw [same] at seen
  exact ⟨h,es,seen,run,safe,race,(cert.paths _ run).2.2.2,size,rest⟩

abbrev ScalarResult := Evidence Cell.program Cell.config (Cell.model 0)
  (Applications.Protected.post 0) cell 2 Scalar.rate 0 6 20

abbrev QueueResult := Evidence program FIFO.parallel (FIFO.model 1) (FIFO.Result 1)
  queue 1 QueueCheck.rate 6 12 40

theorem cellManual : ScalarResult :=
  link explicitCell cellRead (Applications.Protected.Witness.reaches false)

theorem cellGenerated : ScalarResult :=
  link generatedCell cellRead (Applications.Protected.Witness.reaches false)

theorem fifoManual : QueueResult := link explicitFifo fifoRead FIFO.Witness.one
theorem fifoGenerated : QueueResult := link generatedFifo fifoRead FIFO.Witness.one

#print axioms link
#print axioms cellManual
#print axioms cellGenerated
#print axioms fifoManual
#print axioms fifoGenerated

set_option maxHeartbeats 12000000 in
run_meta do
  let env ← getEnv
  let blocked := [`Theseus.Library.Concurrent.FIFO.Witness,`Theseus.Applications.Protected.Witness,
    `ProtocolCheck.ProtectedCompare,`ProtocolCheck.Reached,`ProtocolCheck.Prefix.Explicit,
    ``Applications.Protected.verified,``Applications.Bounded.verified,``Scalar.plan,``QueueCheck.plan]
  checkParts env [`Theseus.Framework.ProtocolSchedule,`ProtocolCompressed] blocked
    [``recover,``accepts,``unique,``exhausted,``staleSequence,``failedReply,``fraction,``client]
  checkPass env [``client] (blocked ++ [`ProtocolCheck.Prefix,``cell,``queue])
    [``Verified.adequacy,``Path.raceFree,``exactRead,``fraction,``total,
     ``Counters.infer,``Schedule.sound,``Schedule.roundTrip]
  checkPass env [``failedReply] blocked
    [``split,``fifoRead,``Prefix.Inferred.check,``prefixLaw,``Grows.saved,``accepts]
  checkPass env [``staleSequence] blocked [``Schedule.unique,``cellRead]
  checkPass env [``exhausted] blocked [``impossible]
  let manual := [``explicitCell,``explicitFifo]
  let auto := [``generatedCell,``generatedFifo]
  for (a,b,old,new,proof,witness,other) in
      [(``cellManual,``cellGenerated,``explicitCell,``generatedCell,``cellRead,
        ``Applications.Protected.Witness.reaches,``FIFO.Witness.one),
       (``fifoManual,``fifoGenerated,``explicitFifo,``generatedFifo,``fifoRead,
        ``FIFO.Witness.one,``Applications.Protected.Witness.reaches)] do
    let need := [``link,``client,``Certificate.paths,``Schedule.decode,proof,witness]
    checkPass env [a] (other :: auto) (old :: need)
    checkPass env [b] (other :: manual) (new :: need)

end ProtocolCheck.Compressed
