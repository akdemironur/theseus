import ProtocolCompare
import ProtocolLink
import Theseus.Framework.ProtocolTotals

/-!
The two proofs consume *the same* linked inputs. The user supplies the source,
model, spatial representation, postcondition, eligibility, room and the method
proof with its exact price. Both routes use the public split/combine rules,
identity replay and the price balance over legal histories.

The explicit route maintains Concurrent.Invariant and reconstructs the ledger
at the boundary using the handwritten counter induction. The generated route
maintains Protocol.Protected with that ledger and a priced sealed future on
every tick. The lock rules themselves are proved by hand in both libraries.
-/
noncomputable section
namespace ProtocolCheck.ProtectedCompare
open Theseus Framework Library Library.Concurrent Logic Logic.Indexed Iris Iris.BI
local bi (IProp CppGF)

variable {O A X : Type} {p : Program} {c : Library.Concurrent.Source O A}
    {d : Model O A X} {r : Resources X} {Q : Log O A → Int → Prop}
    {rate : O → Nat} {total : Nat} {b : Machine O A}

/-- The invariant can be opened at the original room bound and always
    entails the original mutex obligation. It survives every scheduler
    intervention under an arbitrary additional frame. -/
def Framed (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (r : Resources X) : Prop :=
  ∀ (γ : GName) (m : Memory), d.room (remaining c.workers) m →
    ∃ I : Pool O A → Assertion,
      (r.both γ d.start c.workers m ⊢ I (.initial c m)) ∧
      (∀ s, I s ⊢ Invariant p c d r γ s) ∧
      ∀ s u, Tick p c.toInterface s u → ∀ F, I s ∗ F ⊢ |==> (I u ∗ F)

theorem keep {P R : Assertion} (move : P ⊢ |==> R) (F : Assertion) :
    P ∗ F ⊢ |==> (R ∗ F) := by
  fail_if_success exact move
  iintro ⟨H,F⟩
  imod move $$ H with H
  imodintro
  iframe

theorem explicitFrame (v : Verified p c d r Q) : Framed p c d r := by
  intro γ m room
  exact ⟨Invariant p c d r γ, Invariant.allocate room, fun _ => .rfl,
    fun _ _ tick => keep (Invariant.step v tick)⟩

theorem generatedFrame (a : Protocol.Plan p c d r Q rate) : Framed p c d r := by
  intro γ m room
  exact ⟨Protocol.Protected p c d r rate m.blocks.size γ, Protocol.initialPool room,
    fun _ => Protocol.erase, fun _ _ tick => keep (a.step tick)⟩

/-- Exact commitment charges. A pending operation remains in the unpaid
    suffix. Reserving the maximum per operation remains a separate duty. -/
def Paid (c : Library.Concurrent.Source O A) (d : Model O A X) (rate : O → Nat)
    (total : Nat) : Machine O A → Prop
  | .boot _ | .setup _ => Protocol.outstanding rate c.workers = total
  | .running s => Protocol.bill c d rate s.log + Protocol.outstanding rate s.workers = total
  | .finish h _ _ => Protocol.bill c d rate h = total

theorem paid (start : Protocol.outstanding rate c.workers = total)
    (hist : Protocol.IndexedHistory c d b) : Paid c d rate total b := by
  cases b with
  | boot | setup => exact start
  | running s =>
    obtain ⟨_,ledger,_⟩ := hist
    exact (Protocol.balance rate ledger.trace).trans start
  | finish h _ _ =>
    obtain ⟨_,_,ledger,done⟩ := hist
    have bill := (Protocol.balance rate ledger.trace).trans start
    simpa [Paid,Protocol.outstanding,Protocol.unpaid,(done false).1,(done false).2,
      (done true).1,(done true).2] using bill

structure Certificate (p : Program) (c : Library.Concurrent.Source O A) (d : Model O A X)
    (r : Resources X) (Q : Log O A → Int → Prop) (rate : O → Nat) (total : Nat) : Prop where
  verified : Verified p c d r Q
  exact : Protocol.Priced p c.toInterface d r rate
  reserve : ∀ o, d.eligible o → rate o ≤ d.cost
  framed : Framed p c d r
  wp : ∀ γ, initialWorld γ (Theseus.initial p) ⊢ cwp p c d Q (.boot (Theseus.initial p))
  paths : ∀ b, Path p c (.boot (Theseus.initial p)) b →
    Safe p c d Q b ∧ ¬Race.DataRace b.events ∧ Protocol.IndexedHistory c d b ∧ Paid c d rate total b

theorem manualLedger {ws : Workers O A} {h : Log O A} {x : X}
    (tr : Trace c d ws h x) : Protocol.Ledger c d ws h x :=
  ⟨tr,Compare.explicit tr,Protocol.agree tr,Protocol.track tr⟩

theorem manualHistory (safe : Safe p c d Q b) : Protocol.IndexedHistory c d b := by
  cases b with
  | boot | setup => exact manualLedger .empty
  | running s =>
    obtain ⟨x,tr,joined⟩ := safe.1
    exact ⟨x,manualLedger tr,joined⟩
  | finish h es u =>
    obtain ⟨ws,x,tr,done⟩ := safe.1
    exact ⟨ws,x,manualLedger tr,done⟩

/-- Feed the exact operation to the launch rule at its original upper
    bound. Keep the stronger method statement for the caller. -/
theorem explicit (a : Protocol.Plan p c d r Q rate)
    (start : Protocol.outstanding rate c.workers = total) :
    Certificate p c d r Q rate total := by
  have v : Verified p c d r Q := { a.verified with method := a.exact.implements a.reserve }
  refine ⟨v,a.exact,a.reserve,explicitFrame v,v.wp,?_⟩
  intro b path
  obtain ⟨safe,race⟩ := v.adequacy path
  have hist := manualHistory safe
  exact ⟨safe,race,hist,paid start hist⟩

theorem generated (a : Protocol.Plan p c d r Q rate)
    (start : Protocol.outstanding rate c.workers = total) :
    Certificate p c d r Q rate total := by
  refine ⟨a.verified,a.exact,a.reserve,generatedFrame a,a.wp,?_⟩
  intro b path
  obtain ⟨safe,race,hist⟩ := a.all path
  exact ⟨safe,race,hist,paid start hist⟩

open Applications.Protected in
abbrev CellClaim := Certificate Cell.program Cell.config (Cell.model 0) resources (post 0)
  Scalar.rate 0

open FIFO in
abbrev FifoClaim := Certificate program parallel (model Setup.parallel.n)
  (resources Setup.parallel Queue.concrete) (Result Setup.parallel.n) QueueCheck.rate 6

theorem explicitCell : CellClaim := explicit Scalar.plan rfl
theorem generatedCell : CellClaim := generated Scalar.plan rfl
theorem explicitFifo : FifoClaim := explicit QueueCheck.plan rfl
theorem generatedFifo : FifoClaim := generated QueueCheck.plan rfl

#print axioms keep
#print axioms explicitFrame
#print axioms generatedFrame
#print axioms paid
#print axioms manualLedger
#print axioms manualHistory
#print axioms explicit
#print axioms generated
#print axioms explicitCell
#print axioms generatedCell
#print axioms explicitFifo
#print axioms generatedFifo

end ProtocolCheck.ProtectedCompare
