import Theseus.LedgerExit
import Theseus.CoreRegistration

/-! From an explicit call in an arbitrary execution to its eventual
lexical exit. The entire interval in between is unconstrained. It may
contain other declarations, failed arguments, rollback, more explicit
calls and any number of attempts. -/
namespace Theseus.CoreLife
open Ledger

variable {p : Program} {s t : State} {w v : List Event} {b c : Book} {r : Root}
  {a : Addr} {g : Nat} {m : Memory} {k : Code} {vs : Stack} {i : Info}
  {id name : String} {n : Int}

private theorem later_publication (history : replay b v = some c)
    (absent : r ∉ b.roots) (mem : r ∈ c.roots) (live : r.phase = .live)
    (positive : 0 < r.ticket.generation) :
    Event.published r.ticket.addr r.ticket.generation ∈ v := by
  rw [← List.reverse_reverse v] at history ⊢
  generalize v.reverse = l at history ⊢
  induction l generalizing c with
  | nil =>
    change some b = some c at history
    cases history
    contradiction
  | cons e l ih =>
    rw [List.reverse_cons] at history ⊢
    obtain ⟨d,past,step⟩ := replay_snoc history
    have move := (post_sound step).1
    rcases move.origin mem live with prev | ⟨pub,_⟩
    · exact List.mem_append_left _ (ih prev past)
    apply List.mem_append_right
    generalize c.roots = roots, c.members = members, c.pending = pending at move
    cases move <;> try contradiction
    · rename_i ticket gen _ _ _
      have eq : ticket.generation = r.ticket.generation := (congrArg Prod.snd (Option.some.inj pub))
      omega
    · have eq := Option.some.inj pub
      simp only [identityOf,Prod.mk.injEq] at eq
      rw [eq.1,eq.2]
      exact .head _

private theorem new_slot {ls rs : List Root} {ms : List RollbackTrace.Ticket} {d : String}
    (nd : (keys b.roots).Nodup)
    (pos : b.roots = ls ++ ⟨⟨a,g,d⟩,.destroying,ms⟩ :: rs)
    (same : r.ticket.addr = a) (live : r.phase = .live) : r ∉ b.roots := by
  rw [pos] at nd ⊢
  simp only [keys,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at nd
  intro present
  rcases List.mem_append.mp present with prev | rest
  · exact nd.2.2 _ (List.mem_map.mpr ⟨_,prev,same⟩) _ (.head _) rfl
  rcases List.mem_cons.mp rest with eq | last
  · rw [eq] at live; contradiction
  · exact nd.2.1.1 (List.mem_map.mpr ⟨_,last,same⟩)

private theorem different {u z : List Event} {ticket : RollbackTrace.Ticket}
    (unique : (((w ++ [Event.explicit a g]) ++ (u ++ Event.automatic ticket :: z)).filterMap
      Event.entry).Nodup)
    (addr : ticket.addr = a) : g ≠ ticket.generation := by
  rw [List.filterMap_append] at unique
  have left : (a,g) ∈ (w ++ [Event.explicit a g]).filterMap Event.entry := by
    rw [List.filterMap_append]
    exact List.mem_append_right _ (.head _)
  have right : (ticket.addr,ticket.generation) ∈ (u ++ Event.automatic ticket :: z).filterMap Event.entry := by
    rw [List.filterMap_append]
    exact List.mem_append_right _ (.head _)
  exact fun eq => (List.nodup_append.mp unique).2.2 _ left _ right (Prod.ext addr.symm eq)

/-- No lexical history, attempt count, initial owner or generation is an
input. On every normal continuation a strictly newer generation was
actually published between explicit entry and lexical cleanup. -/
theorem Accepted.repaired_exit (h : Accepted p)
    (path : Walk p .all (initial p) w (.live (.eval (.endClass i id name) :: k) vs m))
    (step : Step p .all (.live (.eval (.endClass i id name) :: k) vs m) t)
    (suffix : Walk p .all t v (.final (.normal n))) :
    ∃ a g u z r d, m.lookup id = .ok (.loc a) ∧
      SamePosition w (.live (.eval (.endClass i id name) :: k) vs m) t
        (.explicit a g) a g .live g .destroying ∧
      v = u ++ Event.automatic r.ticket :: z ∧ r.ticket.addr = a ∧
      g < r.ticket.generation ∧ r.ticket.generation = g + reservations u a ∧
      Event.published a r.ticket.generation ∈ u ∧
      let before := w ++ [Event.explicit a g] ++ u
      replay empty before = some d ∧ d.roots.head? = some r ∧ d.members = [] ∧
      r.phase = .live ∧ latest before a = some r.ticket.generation ∧
      Captured before r ∧ Chronological before r.members := by
  obtain ⟨key,old,_,_,_,_,lookup,_,_,_,_,_,_,_,_,position⟩ := h.explicit path step
  let a := key.addr
  let g := old.generation
  have samePosition := position
  obtain ⟨obs,cnt,_,b,ls,rs,d,_,ms,_,post,_,pos⟩ := position
  have prior := path.trans (Walk.single step)
  rw [obs] at prior
  let startSlot : Root := ⟨⟨a,g,d⟩,.destroying,ms⟩
  have member : startSlot ∈ b.roots := by rw [pos]; exact List.mem_append_right _ (.head _)
  obtain ⟨c,fin,_⟩ := h.safety (prior.trans suffix)
  have full := fin.history
  rw [replay_append,post.history] at full
  obtain ⟨u,z,r,b',split,cut,head,empty',live,growth,count,last,_,saved,order⟩ :=
    replay_exit post.history member full fin.valid
  have same : r.ticket.addr = a := growth.addr
  have strict : g < r.ticket.generation := by
    have nd := fin.unique
    rw [split] at nd
    exact Nat.lt_of_le_of_ne growth.mono (different nd same)
  have pub : Event.published a r.ticket.generation ∈ u := by
    have hist := cut
    rw [replay_append,post.history] at hist
    have seen : r ∈ b'.roots := List.mem_of_mem_head? (by rw [head]; rfl)
    have fresh := new_slot post.distinct pos same live
    rw [← same]
    exact later_publication hist fresh seen live (Nat.zero_lt_of_lt strict)
  refine ⟨a,g,u,z,r,b',lookup,?_,split,same,strict,?_,pub,cut,head,empty',live,last,saved,order⟩
  · exact samePosition
  · change r.ticket.generation = reservations _ a at count
    change g = reservations w a at cnt
    rw [cnt]
    simpa [reservations,Event.reservation] using count

end Theseus.CoreLife
