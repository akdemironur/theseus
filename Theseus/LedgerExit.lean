import Theseus.LedgerSafety

/-! Liveness of each lexical obligation along any given normal execution.
The cut may well be in an unfilled lifetime gap. A modeled escaping
exception interrupts this obligation and is intentionally excluded. -/
namespace Theseus.Ledger
open RollbackTrace

variable {w v : List Event} {b c : Book} {r s : Root} {n : Int}

/-- A retained gap can only be filled by a further reservation.
The inequality is on generations of the *same* address. -/
structure Successor (r s : Root) : Prop where
  addr : s.ticket.addr = r.ticket.addr
  name : s.ticket.dtor = r.ticket.dtor
  mono : r.ticket.generation ≤ s.ticket.generation
  ended : r.phase = .ended → r.ticket.generation = s.ticket.generation → s.phase = .ended

theorem Successor.refl (r : Root) : Successor r r := ⟨rfl,rfl,Nat.le_refl _,fun h _ => h⟩

theorem Successor.trans {x : Root} (h : Successor r s) (more : Successor s x) :
    Successor r x := by
  refine ⟨more.addr.trans h.addr,more.name.trans h.name,Nat.le_trans h.mono more.mono,?_⟩
  intro retired same
  have lower := h.mono
  have upper := more.mono
  exact more.ended (h.ended retired (by omega)) (by omega)

/-- A book update either retains this lexical slot or consumes it as
the head of the queue at automatic dispatch. -/
theorem Move.persist {xs ms pen event} (mv : Move b event xs ms pen) (mem : r ∈ b.roots) :
    (∃ s ∈ xs, Successor r s) ∨
      (event = .automatic r.ticket ∧ b.roots = r :: xs ∧ b.members = [] ∧
       r.phase = .live ∧ ms = r.members) := by
  cases mv with
  | temp | adopt | endOther | pop => exact .inl ⟨_,mem,.refl _⟩
  | fresh => exact .inl ⟨_,.tail _ mem,.refl _⟩
  | exit _ nil eq phase =>
    rw [eq] at mem
    rcases List.mem_cons.mp mem with rfl | old
    · exact .inr ⟨rfl,eq,nil,phase,rfl⟩
    · exact .inl ⟨_,old,.refl _⟩
  | destroy eq phase | reserve eq phase | start eq phase | publish eq phase | retire eq phase =>
    rw [eq] at mem
    left
    rcases List.mem_append.mp mem with left | right
    · exact ⟨_,List.mem_append.mpr (.inl left),.refl _⟩
    rcases List.mem_cons.mp right with rfl | old
    · refine ⟨_,List.mem_append.mpr (.inr (.head _)),rfl,rfl,?_,?_⟩
      · first | exact Nat.le_refl _ | exact Nat.le_succ _
      · simp [phase]
    · exact ⟨_,List.mem_append.mpr (.inr (.tail _ old)),.refl _⟩

theorem replay_exit (history : replay empty w = some b)
    (mem : r ∈ b.roots) (rest : replay b v = some c)
    (fin : valid c (.final (.normal n)) = true) :
    ∃ before after s d, v = before ++ .automatic s.ticket :: after ∧
      replay empty (w ++ before) = some d ∧ d.roots.head? = some s ∧ d.members = [] ∧
      s.phase = .live ∧ Successor r s ∧
      s.ticket.generation = reservations (w ++ before) r.ticket.addr ∧
      latest (w ++ before) r.ticket.addr = some s.ticket.generation ∧
      (r.phase = .ended → r.ticket.generation < s.ticket.generation) ∧
      Captured (w ++ before) s ∧ Chronological (w ++ before) s.members := by
  induction v generalizing w r b with
  | nil =>
    change some b = some c at rest
    cases rest
    rw [(valid_normal fin).1] at mem
    contradiction
  | cons e v ih =>
    obtain ⟨d,step,tail⟩ := Option.bind_eq_some_iff.mp rest
    rcases (post_sound step).1.persist mem with ⟨x,hx,keep⟩ | ⟨rfl,head,nil,live,_⟩
    · have prior : replay empty (w ++ [e]) = some d := by
        rw [replay_append,history]; simp [replay,step]
      obtain ⟨u,v,s,y,eq,path,atHead,clear,live,next,gen,pub,_,frozen,order⟩ := ih prior hx tail
      have growth := keep.trans next
      rw [List.append_assoc] at path gen pub frozen order
      rw [keep.addr] at gen pub
      refine ⟨e :: u,v,s,y,by rw [eq]; rfl,path,atHead,clear,live,growth,gen,pub,?_,frozen,order⟩
      intro ended
      exact Nat.lt_of_le_of_ne growth.mono (fun eq => by
        have := growth.ended ended eq
        rw [live] at this
        contradiction)
    · have now := replay_generation history _ mem
      refine ⟨[],v,r,b,rfl,by simpa,by rw [head]; rfl,nil,live,.refl _,?_,?_,?_,?_,?_⟩
      · simpa using now.1
      · simpa using now.2 live
      · simp [live]
      · simpa using replay_frozen history _ mem live
      · simpa using (replay_chronological history).2 _ mem live

end Theseus.Ledger

namespace Theseus.CoreLife
open Ledger

/-- Each outstanding declaration at a cut has a later lexical call in
the given normal run. In particular, omitting repair after an explicit
destructor or failed attempt cannot yield a normal return. -/
theorem Accepted.lexical_exit {p : Program} {w v : List Event} {t : State} {n : Int}
    (h : Accepted p) (path : Walk p .all (initial p) w t)
    (suffix : Walk p .all t v (.final (.normal n))) :
    ∃ b, Invariant w t b ∧ ∀ r ∈ b.roots,
    ∃ before after s d, v = before ++ .automatic s.ticket :: after ∧
      replay empty (w ++ before) = some d ∧ d.roots.head? = some s ∧ d.members = [] ∧
      s.phase = .live ∧ Successor r s ∧
      s.ticket.generation = reservations (w ++ before) r.ticket.addr ∧
      latest (w ++ before) r.ticket.addr = some s.ticket.generation ∧
      (r.phase = .ended → r.ticket.generation < s.ticket.generation) ∧
      Captured (w ++ before) s ∧ Chronological (w ++ before) s.members := by
  obtain ⟨b,pre,_⟩ := h.safety path
  obtain ⟨c,last,_⟩ := h.safety (path.trans suffix)
  have eq := last.history
  rw [replay_append,pre.history] at eq
  exact ⟨b,pre,fun _ mem => replay_exit pre.history mem eq last.valid⟩

end Theseus.CoreLife
