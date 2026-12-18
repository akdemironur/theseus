import Theseus.LedgerProof

/-! A root's generation counts reservations, not successful constructions.
The last publication in the actual history (initial registration included)
is the only live generation eligible for lexical dispatch. -/

namespace Theseus.Ledger
open RollbackTrace

variable {w : List Event} {b c : Book} {a : Addr} {e : Event}
  {r : Root} {xs ls rs : List Root} {ms : List Ticket} {u : Option Ticket}

def Event.reservation : Event → Option Addr
  | .reserved x _ => some x
  | _ => none

def Event.publication : Event → Option (Addr × Nat)
  | .published x n => some (x,n)
  | .registered t false => some (t.addr,t.generation)
  | _ => none

def reservations (w : List Event) (a : Addr) : Nat :=
  (w.filter fun e => decide (e.reservation = some a)).length

def latest (w : List Event) (a : Addr) : Option Nat :=
  w.foldl (fun prev e =>
    match e.publication with
    | some (x,g) => if x = a then some g else prev
    | none => prev) none

def keys (xs : List Root) := xs.map (·.ticket.addr)

private theorem keys_split (h : (keys (ls ++ r :: rs)).Nodup) :
    ∀ s ∈ ls ++ rs, r.ticket.addr ≠ s.ticket.addr := by
  simp only [keys,List.map_append,List.map_cons,List.nodup_append,List.nodup_cons] at h
  intro s hs eq
  rcases List.mem_append.mp hs with l | r'
  · exact h.2.2 _ (List.mem_map.mpr ⟨s,l,rfl⟩) _ (.head _) eq.symm
  · exact h.2.1.1 (List.mem_map.mpr ⟨s,r',eq.symm⟩)

theorem Move.distinct (mv : Move b e xs ms u) (nd : (keys b.roots).Nodup) :
    (keys xs).Nodup := by
  cases mv with
  | temp | adopt | endOther | pop => exact nd
  | fresh _ _ fresh _ =>
    exact List.nodup_cons.mpr ⟨fun h =>
      let ⟨s,hs,eq⟩ := List.mem_map.mp h
      fresh _ hs eq, nd⟩
  | destroy eq | reserve eq | start eq | publish eq | retire eq =>
    rw [eq] at nd
    simpa [keys] using nd
  | exit _ _ eq _ =>
    rw [eq] at nd
    exact (List.nodup_cons.mp nd).2

theorem replay_distinct (h : replay empty w = some b) : (keys b.roots).Nodup := by
  refine replay_induction (fun _ b => (keys b.roots).Nodup) .nil ?_ h
  exact fun _ _ _ _ ih step => (post_sound step).1.distinct ih

/-- Once a reservation has occurred the root either still has a lexical
slot or already has an entry. This rules out a second fresh declaration
at an old address without storing a set of expired slots. -/
private def Accounted (w : List Event) (roots : List Root) (entered : List (Addr × Nat)) :=
  ∀ a, reservations w a ≠ 0 → a ∈ keys roots ∨ a ∈ entered.map Prod.fst

private theorem Move.keep (mv : Move b e xs ms u) :
    ∀ a ∈ keys b.roots, a ∈ keys xs ∨ a ∈ e.entry.toList.map Prod.fst := by
  intro a h
  cases mv with
  | temp | adopt | endOther | pop => exact .inl h
  | fresh => exact .inl (.tail _ h)
  | destroy eq | reserve eq | start eq | publish eq | retire eq =>
    rw [eq] at h
    exact .inl (by simpa [keys] using h)
  | exit _ _ eq _ =>
    rw [eq] at h
    rcases List.mem_cons.mp h with rfl | inTail
    · exact .inr (.head _)
    · exact .inl inTail

private theorem Move.reserved (mv : Move b e xs ms u) (occ : e.reservation = some a) :
    a ∈ keys xs := by
  cases mv <;> try contradiction
  cases occ
  simp [keys]

private theorem accounted (h : replay empty w = some b) :
    Accounted w b.roots b.entered := by
  refine replay_induction (fun w b => Accounted w b.roots b.entered) ?_ ?_ h
  · simp [Accounted,reservations]
  intro w b e c ih step a nz
  obtain ⟨mv,eq,_⟩ := post_sound step
  by_cases fresh : e.reservation = some a
  · exact .inl (mv.reserved fresh)
  have ne : reservations w a ≠ 0 := by simpa [reservations,fresh] using nz
  rw [eq,List.map_append,List.mem_append]
  rcases ih a ne with hr | he
  · exact (mv.keep _ hr).imp_right Or.inl
  · exact .inr (.inr he)

def Current (w : List Event) (r : Root) : Prop :=
  r.ticket.generation = reservations w r.ticket.addr ∧
    (r.phase = .live → latest w r.ticket.addr = some r.ticket.generation)

private theorem Current.keep (h : Current w r)
    (n : e.reservation ≠ some r.ticket.addr)
    (l : e.publication.map Prod.fst ≠ some r.ticket.addr) : Current (w ++ [e]) r := by
  have eq : latest (w ++ [e]) r.ticket.addr = latest w r.ticket.addr := by
    cases pub : e.publication with
    | none => simp [latest,pub]
    | some pair =>
      obtain ⟨a,g⟩ := pair
      simp [pub] at l
      simp [latest,pub,l]
  exact ⟨by simpa [reservations,n] using h.1,fun live => eq.trans (h.2 live)⟩

private theorem current_focus {x : Root}
    (pre : ∀ s ∈ b.roots, Current w s) (nd : (keys b.roots).Nodup)
    (eq : b.roots = ls ++ r :: rs)
    (n : ∀ s : Root, r.ticket.addr ≠ s.ticket.addr → e.reservation ≠ some s.ticket.addr)
    (l : ∀ s : Root, r.ticket.addr ≠ s.ticket.addr → e.publication.map Prod.fst ≠ some s.ticket.addr)
    (new : Current w r → Current (w ++ [e]) x) :
    ∀ s ∈ ls ++ x :: rs, Current (w ++ [e]) s := by
  rw [eq] at pre nd
  have untouched (s : Root) (h : s ∈ ls ++ rs) : Current (w ++ [e]) s := by
    have ne := keys_split nd _ h
    apply Current.keep _ (n _ ne) (l _ ne)
    apply pre
    simp only [List.mem_append, List.mem_cons] at *
    exact h.imp_right Or.inr
  intro s h
  rcases List.mem_append.mp h with h | h
  · exact untouched s (List.mem_append.mpr (.inl h))
  rcases List.mem_cons.mp h with rfl | h
  · exact new (pre _ (List.mem_append.mpr (.inr (.head _))))
  · exact untouched s (List.mem_append.mpr (.inr h))

private theorem Move.current (mv : Move b e xs ms u)
    (pre : ∀ s ∈ b.roots, Current w s) (nd : (keys b.roots).Nodup)
    (acc : Accounted w b.roots b.entered) :
    ∀ s ∈ xs, Current (w ++ [e]) s := by
  cases mv with
  | temp | adopt | endOther | pop =>
    exact fun _ h => (pre _ h).keep (by simp [Event.reservation]) (by simp [Event.publication])
  | @fresh t gen _ fresh never =>
    intro s h
    rcases List.mem_cons.mp h with rfl | old
    · have zero : reservations w t.addr = 0 := by
        apply Classical.byContradiction; intro ne
        rcases acc t.addr ne with old | gone
        · obtain ⟨x,hx,e⟩ := List.mem_map.mp old
          exact fresh x hx e
        · obtain ⟨j,hj,e⟩ := List.mem_map.mp gone
          exact never j hj e
      unfold reservations at zero
      simp [Current,reservations,gen,latest,Event.publication,Event.reservation]
      exact zero.symm
    · exact (pre _ old).keep (by simp [Event.reservation])
        (by simp [Event.publication,Ne.symm (fresh _ old)])
  | exit _ _ eq _ =>
    rw [eq] at pre
    exact fun _ h => (pre _ (.tail _ h)).keep (by simp [Event.reservation]) (by simp [Event.publication])
  | destroy eq | start eq | retire eq =>
    apply current_focus pre nd eq (by simp [Event.reservation]) (by simp [Event.publication])
    intro prev
    exact ⟨by simpa [reservations,Event.reservation] using prev.1, by simp⟩
  | reserve eq =>
    apply current_focus pre nd eq (by simp [Event.reservation]) (by simp [Event.publication])
    intro prev
    exact ⟨by simpa [reservations,Event.reservation] using prev.1, by simp⟩
  | publish eq =>
    apply current_focus pre nd eq (by simp [Event.reservation]) (by simp [Event.publication])
    intro prev
    exact ⟨by simpa [reservations,Event.reservation] using prev.1,
      by simp [latest,Event.publication]⟩

theorem replay_generation (h : replay empty w = some b) :
    ∀ r ∈ b.roots, Current w r := by
  refine (replay_induction (fun w b =>
    replay empty w = some b ∧ ∀ r ∈ b.roots, Current w r)
    ⟨rfl,by simp [empty]⟩ ?_ h).2
  rintro w b e c ⟨prior,pre⟩ step
  exact ⟨by rw [replay_append, prior]; simp [replay,step],
    (post_sound step).1.current pre (replay_distinct prior) (accounted prior)⟩

/-- Implicit dispatch of a root requires its *last* publication and
the generation counts all prior attempts, even those whose arguments
threw. Alternatively the newest outstanding member enters. -/
theorem replay_latest {t : Ticket} (h : replay empty (w ++ [.automatic t]) = some c) :
    ∃ b, replay empty w = some b ∧ b.pending = none ∧
      ((b.members = t :: c.members ∧ c.roots = b.roots) ∨
       (b.members = [] ∧ b.roots = ⟨t,.live,c.members⟩ :: c.roots ∧
        t.generation = reservations w t.addr ∧ latest w t.addr = some t.generation)) := by
  obtain ⟨b,prior,pen,mem | ⟨nil,head⟩⟩ := replay_dispatch h
  · exact ⟨b,prior,pen,.inl mem⟩
  · have now := replay_generation prior (⟨t,.live,c.members⟩ : Root) (by rw [head]; exact .head _)
    exact ⟨b,prior,pen,.inr ⟨nil,head,now.1,now.2 rfl⟩⟩

/-- A reservation consumes a generation immediately. Both sides of
the lexical slot, including younger siblings, are preserved. -/
theorem replay_reserve {g : Nat} (h : replay empty (w ++ [.reserved a g]) = some c) :
    g = reservations w a + 1 ∧
      ∃ b ls r rs, replay empty w = some b ∧ b.roots = ls ++ r :: rs ∧
        r.ticket.addr = a ∧ r.phase = .ended ∧
        c.roots = ls ++ {r with phase := .reserved, ticket.generation := g} :: rs := by
  obtain ⟨b,hb,step⟩ := replay_snoc h
  have mv := (post_sound step).1
  generalize er : c.roots = roots, em : c.members = members, ep : c.pending = pen at mv
  generalize he : Event.reserved a g = ev at mv
  cases mv <;> try contradiction
  rename_i ls rs r eq ph _ _
  cases he
  have now := replay_generation hb _ (by rw [eq]; exact List.mem_append.mpr (.inr (.head _)))
  exact ⟨congrArg (· + 1) now.1, b,ls,r,rs,hb,eq,rfl,ph,rfl⟩

end Theseus.Ledger
