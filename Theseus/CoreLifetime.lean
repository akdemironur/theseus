import Theseus.LedgerCleanup
import Theseus.LedgerProtocol
import Theseus.CoreAccess
import Theseus.OwnedLists

/-! Integrated cut and interval results. There is a single book for
the actual history. All one-step facts, projections and obligations
below refer to that book. None is supplied to the validator. -/
namespace Theseus.CoreLife
open Ledger

variable {p : Program} {s t : State} {w v : List Event} {b : Book}

/-- Every accepted program takes a real first step and has a complete
execution. The ledger projection of an instruction can be empty. -/
theorem Accepted.nonempty (a : Accepted p) :
    ∃ t v o, Step p .all (initial p) t ∧ Walk p .all t v (.final o) ∧ Permitted o := by
  rcases progress p (initial p) with ⟨o,fin⟩ | ⟨_,t,mv⟩
  · unfold initial at fin
    split at fin
    · cases fin
    · rename_i missing
      exact False.elim (a.no_fault (.unsupported "missing main")
        (by unfold initial; rw [missing]; exact .refl))
  · have st : Step p .all (initial p) t := step_sound mv
    obtain ⟨v,o,run,ok⟩ := a.extend (.single st)
    exact ⟨t,v,o,st,run,ok⟩

theorem Invariant.unique_book {c : Book} (i : Invariant w s b) (j : Invariant w s c) :
    b = c := Option.some.inj (i.history.symm.trans j.history)

/-- A consequence of acceptance at a given cut. The inductive
invariant itself still describes only the present and the past. -/
structure Guarantees (p : Program) (w : List Event) (s : State) (b : Book) : Prop where
  current : Invariant w s b
  next : ∀ t, Step p .all s t →
    ∃ d, Transition s t b d ∧ Invariant (w ++ observe s t) t d
  declarations : (b.roots.map Root.slot).Sublist (w.filterMap Event.declaration).reverse
  started : ∀ r ∈ b.roots, ∃ pre mid,
    w = pre ++ Event.registered ⟨r.ticket.addr,0,r.ticket.dtor⟩ false :: mid ∧
    Protocol r.ticket.addr 0 .live (mid.filter (rootEvent r.ticket.addr))
      r.ticket.generation r.phase
  intervals : ∀ {v t}, Walk p .all s v t →
    ∃ c, Invariant (w ++ v) t c ∧ Ordered b v c
  normal : ∀ {v n}, Walk p .all s v (.final (.normal n)) →
    (b.roots.map Root.slot).Sublist ((v.filterMap Event.dispatch).map ticketSlot) ∧
    (b.members.map identityOf).Sublist (v.filterMap Event.entry) ∧
    ∀ r ∈ b.roots, (r.due.map identityOf).Sublist (v.filterMap Event.entry) ∧
      ∃ mid post last, v = mid ++ Event.automatic ⟨r.ticket.addr,last,r.ticket.dtor⟩ :: post ∧
        Protocol r.ticket.addr r.ticket.generation r.phase
          (mid.filter (rootEvent r.ticket.addr)) last .live

theorem Accepted.guarantees (a : Accepted p) (path : Walk p .all (initial p) w s) :
    ∃ b, Guarantees p w s b := by
  obtain ⟨b,i,next⟩ := a.safety path
  obtain ⟨d,j,protocol⟩ := a.root_protocol path
  obtain rfl := i.unique_book j
  refine ⟨b,i,next,replay_reverse i.history,fun r m => (protocol r m).1,?_,?_⟩
  · intro v t part
    obtain ⟨_,c,cut,finish,order⟩ := a.cleanup_order path part
    exact ⟨c,finish,i.unique_book cut ▸ order⟩
  · intro v n part
    obtain ⟨_,cut,slots,active,trees⟩ := a.normal_cleanup path part
    obtain rfl := i.unique_book cut
    exact ⟨slots,active,fun r m => ⟨trees r m,(protocol r m).2 part⟩⟩

theorem lifetime_guarantees (a : Accepted p) :
    Declarative p ∧
    (∀ {w s}, Walk p .all (initial p) w s → ∃ b, Guarantees p w s b) ∧
    (∀ f, ¬Reaches p .all (initial p) (.final (.fault f))) ∧
    Acc (fun t s => Step p .all s t) (initial p) ∧
    (∃ t v o, Step p .all (initial p) t ∧ Walk p .all t v (.final o) ∧ Permitted o) := by
  obtain ⟨decl,_,safe,term,_⟩ := lifetime_safety a
  exact ⟨decl,a.guarantees,safe,term,a.nonempty⟩

end Theseus.CoreLife
