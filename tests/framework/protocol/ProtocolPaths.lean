import ProtocolLink
import Theseus.Framework.ProtocolTotals

/-! Prefix extension for actual scheduler paths. Every complete run
    charges exactly the original scripts, including failed operations. -/
namespace ProtocolCheck.Paths
open Theseus Framework Library Library.Concurrent

variable {O A X : Type} {c : Source O A} {d : Model O A X} {p : Program}
    {r : Resources X} {Q : Log O A → Int → Prop} {rate : O → Nat}
    {a b : Machine O A} {h : Log O A} {es : List Race.Event} {u : State}

theorem appendOnly (more : Path p c a b) : a.log <+: b.log := by
  induction more with
  | refl => exact List.prefix_refl _
  | @snoc v w _ step ih =>
    apply ih.trans
    cases step with
    | running tick =>
      cases tick with
      | call | ret | unlock => exact ⟨[_],rfl⟩
      | _ => exact List.prefix_refl _
    | _ => exact List.prefix_refl _

theorem appendPath (before : Path p c (.boot (initial p)) a) (more : Path p c a b) :
    Path p c (.boot (initial p)) b := by
  induction more with
  | refl => exact before
  | snoc _ next ih => exact ih.snoc next

theorem checked (plan : Protocol.Plan p c d r Q rate) (path : Path p c (.boot (initial p)) b) :
    ∃ ws x, Protocol.Ledger c d ws b.log x := by
  have ledger := (plan.all path).2.2
  cases b with
  | boot | setup => exact ⟨_,_,ledger⟩
  | running s => obtain ⟨x,live,_⟩ := ledger;exact ⟨_,x,live⟩
  | finish => obtain ⟨ws,x,live,_⟩ := ledger;exact ⟨ws,x,live⟩

theorem suffix (plan : Protocol.Plan p c d r Q rate)
    (before : Path p c (.boot (initial p)) a) (more : Path p c a b) :
    let start := Protocol.replay c d a.log
    let finish := Protocol.replay c d b.log
    (∃ tail, b.log = a.log ++ tail ∧ Protocol.Extension d start tail finish) ∧
      ∀ t i, Protocol.Grows (start.index t i) (finish.index t i) := by
  obtain ⟨_,_,ledger⟩ := checked plan (appendPath before more)
  obtain ⟨tail,eq⟩ := appendOnly more
  have tr := ledger.trace
  rw [← eq] at tr
  obtain ⟨_,cont,mono⟩ := Protocol.prefixLaw (h:=a.log) tr
  dsimp only
  rw [← eq]
  exact ⟨⟨tail,rfl,cont⟩,mono⟩

theorem full (plan : Protocol.Plan p c d r Q rate)
    (path : Path p c (.boot (initial p)) (.finish h es u)) :
    Protocol.bill c d rate h = (c.scripts false |>.map rate).sum + (c.scripts true |>.map rate).sum ∧
    h.countP Protocol.Counters.isCommit = Protocol.Counters.count c ∧
    h.countP Protocol.Counters.isCall = h.countP Protocol.Counters.isCommit ∧
    h.countP Protocol.Counters.isRet = h.countP Protocol.Counters.isCommit := by
  obtain ⟨_,_,ledger,done⟩ := (plan.all path).2.2
  exact Protocol.total rate ledger.trace done

theorem scalar {h : Log Unit Int}
    (path : Path Cell.program Cell.config (.boot (initial Cell.program)) (.finish h es u)) :
    Protocol.bill Cell.config (Cell.model 0) Scalar.rate h = 0 ∧
    h.countP Protocol.Counters.isCommit = 2 := by
  have paid := full Scalar.plan path
  exact ⟨paid.1,paid.2.1⟩

theorem queue {h : Log FIFO.Op FIFO.Answer}
    (path : Path program FIFO.parallel (.boot (initial program)) (.finish h es u)) :
    Protocol.bill FIFO.parallel (FIFO.model 1) QueueCheck.rate h = 6 ∧
    h.countP Protocol.Counters.isCommit = 4 := by
  have paid := full QueueCheck.plan path
  exact ⟨paid.1,paid.2.1⟩

#print axioms suffix
#print axioms queue
end ProtocolCheck.Paths
