import Theseus.LedgerBoundary
import Theseus.CoreSafety

/-! Specialize the integrated prefix theorem at the replacement
instructions. Each position below is a cut of the actual program.
Neither a ClassKey nor a prior lexical history is supplied by the
caller at the initial explicit destruction or a reservation. -/

namespace Theseus.CoreLife
open Ledger Memory

variable {p : Program} {m out : Memory} {key : ClassKey} {i j : Info}
  {k : Code} {vs : Stack} {id name : String} {e : Expr} {s t : State}
  {b c : Book} {w : List Event} {old : Block} {a : Addr} {g n : Nat}
  {ph next : Phase} {event : Event}

/-- The entire list of younger siblings, the entire list of older
siblings and the destructor name are unchanged. Only the generation,
phase and owned members of the selected slot may change. -/
def SamePosition (w : List Event) (s t : State) (event : Event) (a : Addr)
    (g : Nat) (ph : Phase) (n : Nat) (next : Phase) : Prop :=
  observe s t = [event] ∧ g = reservations w a ∧
  ∃ b c ls rs d before after, Invariant w s b ∧
    Invariant (w ++ [event]) t c ∧
    b.roots = ls ++ ⟨⟨a,g,d⟩,ph,before⟩ :: rs ∧
    c.roots = ls ++ ⟨⟨a,n,d⟩,next,after⟩ :: rs

private theorem position {ls rs : List Root} {r : Root} {ms : List RollbackTrace.Ticket}
    (obs : observe s t = [event]) (pre : Invariant w s b)
    (post : Invariant (w ++ [event]) t c)
    (prior : b.roots = ls ++ r :: rs)
    (dest : c.roots = ls ++ ⟨⟨r.ticket.addr,n,r.ticket.dtor⟩,next,ms⟩ :: rs) :
    SamePosition w s t event r.ticket.addr r.ticket.generation r.phase n next := by
  have live : r ∈ b.roots := by rw [prior]; exact List.mem_append.mpr (.inr (.head _))
  exact ⟨obs,(pre.generations _ live).1,b,c,ls,rs,r.ticket.dtor,r.members,ms,pre,post,prior,dest⟩

theorem SamePosition.phase (h : SamePosition w (.live k vs m) t event a g ph n next)
    (slot : m.blocks[a.block]? = some (some old)) :
    old.phase = ph ∧ old.generation = g := by
  obtain ⟨_,_,b,_,ls,rs,d,before,_,pre,_,roots,_⟩ := h
  have here : (⟨⟨a,g,d⟩,ph,before⟩ : Root) ∈ b.roots := by
    rw [roots]; exact List.mem_append.mpr (.inr (.head _))
  obtain ⟨⟨x,hx,_,hp,hg,_⟩,_⟩ := pre.current.2.1.roots _ here
  change m.blocks[a.block]? = _ at hx
  rw [slot] at hx
  cases hx
  exact ⟨hp,hg⟩

private theorem one_event (pre : Invariant w s b) (after : Invariant (w ++ [event]) t c) :
    Move b event c.roots c.members c.pending := by
  obtain ⟨x,hx,step⟩ := replay_snoc after.history
  rw [pre.history] at hx
  cases hx; exact (post_sound step).1

private theorem explicit_position (obs : observe s t = [.explicit a g])
    (pre : Invariant w s b) (after : Invariant (w ++ [.explicit a g]) t c) :
    SamePosition w s t (.explicit a g) a g .live g .destroying := by
  have mv := one_event pre after
  generalize er : c.roots = roots, c.members = members, c.pending = pen at mv
  generalize he : Event.explicit a g = ev at mv
  cases mv <;> try contradiction
  rename_i ls rs r eq phase _ _
  cases he
  rw [← phase]
  exact position obs pre after eq er

theorem Accepted.explicit (h : Accepted p)
    (path : Walk p .all (initial p) w (.live (.eval (.endClass i id name) :: k) vs m))
    (step : Step p .all (.live (.eval (.endClass i id name) :: k) vs m) t) :
    ∃ key old during code out, t = .live code vs out ∧
      m.lookup id = .ok (.loc key.addr) ∧ key.name = name ∧
      (ClassTarget p m id name key ∨ NestedTarget p m id name key) ∧
      m.blocks[key.addr.block]? = some (some old) ∧ old.phase = .live ∧
      m.beginDestruction (.loc key.addr) = .ok during ∧ during.scopes = m.scopes ∧
      (out = during ∨ Caller during out) ∧
      out.blocks[key.addr.block]? = some (some {old with phase := .destroying}) ∧
      SamePosition w (.live (.eval (.endClass i id name) :: k) vs m) t
        (.explicit key.addr old.generation) key.addr old.generation .live old.generation .destroying := by
  obtain ⟨_,prior,all⟩ := h.safety path
  obtain ⟨_,_,after⟩ := all _ step
  obtain ⟨key,x,during,code,out,eq,sel,ty,target,hx,live,begin,scopes,frame,image,obs⟩ :=
    Ledger.endClass step after.valid
  rw [obs] at after
  exact ⟨_,_,_,_,_,eq,sel,ty,target,hx,live,begin,scopes,frame,image,
    explicit_position obs prior after⟩

private theorem reserved_position (obs : observe s t = [.reserved a (g+1)])
    (pre : Invariant w s b) (after : Invariant (w ++ [.reserved a (g+1)]) t c) :
    SamePosition w s t (.reserved a (g+1)) a g .ended (g+1) .reserved := by
  have mv := one_event pre after
  generalize er : c.roots = roots, c.members = members, c.pending = pen at mv
  generalize he : Event.reserved a (g+1) = ev at mv
  cases mv <;> try contradiction
  rename_i ls rs r eq phase _ _
  cases he
  rw [← phase]
  exact position obs pre after eq er

theorem Accepted.reservation (h : Accepted p)
    (path : Walk p .all (initial p) w (.live (.eval (.placeClass i id name e) :: k) vs m))
    (step : Step p .all (.live (.eval (.placeClass i id name e) :: k) vs m) t) :
    ∃ key out old, t = .live (.eval e :: .commitClass i key :: k) vs out ∧
      Reservation p m out id name key old ∧ old.phase = .ended ∧
      SamePosition w (.live (.eval (.placeClass i id name e) :: k) vs m) t
        (.reserved key.addr (old.generation + 1)) key.addr old.generation .ended
        (old.generation + 1) .reserved := by
  obtain ⟨_,prior,all⟩ := h.safety path
  obtain ⟨_,_,after⟩ := all _ step
  obtain ⟨key,out,x,eq,info,obs⟩ := Ledger.placeClass step after.valid
  rw [obs] at after
  have pos := reserved_position obs prior after
  exact ⟨_,_,_,eq,info,(pos.phase info.original).1,pos⟩

private theorem started_position (obs : observe s t = [.started a g])
    (pre : Invariant w s b) (after : Invariant (w ++ [.started a g]) t c) :
    SamePosition w s t (.started a g) a g .reserved g .constructing := by
  have mv := one_event pre after
  generalize er : c.roots = roots, c.members = members, c.pending = pen at mv
  generalize he : Event.started a g = ev at mv
  cases mv <;> try contradiction
  rename_i ls rs r eq phase _ _
  cases he
  rw [← phase]
  exact position obs pre after eq er

theorem Accepted.constructor_entry {ctor : String} {order : List Nat} (h : Accepted p)
    (path : Walk p .all (initial p) w
      (.live (.construct i ctor order :: .commitClass j key :: k) vs m))
    (step : Step p .all (.live (.construct i ctor order :: .commitClass j key :: k) vs m) t) :
    ∃ mid old code out, t = .live code (gather order vs).2 out ∧
      RetainedSlot p m mid key old (.start false) ∧ old.phase = .reserved ∧
      Building out key.addr old.generation ∧
      SamePosition w (.live (.construct i ctor order :: .commitClass j key :: k) vs m) t
        (.started key.addr old.generation) key.addr old.generation .reserved
        old.generation .constructing := by
  obtain ⟨_,prior,all⟩ := h.safety path
  obtain ⟨_,_,after⟩ := all _ step
  obtain ⟨mid,x,code,out,eq,info,ph,now,obs⟩ := Ledger.startClass step after.valid
  rw [obs] at after
  exact ⟨_,_,_,_,eq,info,ph,now,started_position obs prior after⟩

private theorem published_position (obs : observe s t = [.published a g])
    (pre : Invariant w s b) (after : Invariant (w ++ [.published a g]) t c) :
    SamePosition w s t (.published a g) a g .constructing g .live := by
  have mv := one_event pre after
  generalize er : c.roots = roots, c.members = members, c.pending = pen at mv
  generalize he : Event.published a g = ev at mv
  cases mv <;> try contradiction
  rename_i ls rs r eq phase _
  cases he
  rw [← phase]
  exact position obs pre after eq er

theorem Accepted.publication (h : Accepted p)
    (path : Walk p .all (initial p) w (.live (.commitClass i key :: k) vs m))
    (step : Step p .all (.live (.commitClass i key :: k) vs m) t) :
    ∃ out old, t = .live k (.ptr key.addr :: vs) out ∧ Publication p m out key old ∧
      SamePosition w (.live (.commitClass i key :: k) vs m) t
        (.published key.addr old.generation) key.addr old.generation .constructing
        old.generation .live := by
  obtain ⟨_,prior,all⟩ := h.safety path
  obtain ⟨_,_,after⟩ := all _ step
  obtain ⟨out,x,eq,info,obs⟩ := Ledger.commitClass step after.valid
  rw [obs] at after
  exact ⟨_,_,eq,info,published_position obs prior after⟩

theorem Accepted.retirement (h : Accepted p)
    (path : Walk p .all (initial p) w (.live (.retireClass i key :: k) vs m))
    (step : Step p .all (.live (.retireClass i key :: k) vs m) t) :
    (∃ out old, t = .live k vs out ∧ Retirement p m out key old i.atLoc ∧
      observe (.live (.retireClass i key :: k) vs m) t = [.retired key.addr old.generation]) ∨
    (∃ ids x, NestedSlot p m key.id key.name key ids ∧ m.blocks[key.addr.block]? = some (some x) ∧
      (x.phase = .reserved ∨ x.phase = .constructing ∨ x.phase = .destroying) ∧
      t = .live (retainedCleanup m i key k) vs m ∧
      observe (.live (.retireClass i key :: k) vs m) t = []) := by
  obtain ⟨_,_,all⟩ := h.safety path
  obtain ⟨_,_,after⟩ := all _ step
  exact Ledger.retireClass step after.valid

theorem Accepted.finish_retirement (h : Accepted p)
    (path : Walk p .all (initial p) w (.live (.finishClass i key :: k) vs m))
    (step : Step p .all (.live (.finishClass i key :: k) vs m) t) :
    ∃ out old, t = .live k vs out ∧ Retirement p m out key old i.atLoc ∧
      observe (.live (.finishClass i key :: k) vs m) t = [.retired key.addr old.generation] := by
  obtain ⟨_,_,all⟩ := h.safety path
  obtain ⟨_,_,after⟩ := all _ step
  exact Ledger.finishClass step after.valid

end Theseus.CoreLife
