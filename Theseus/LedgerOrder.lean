import Theseus.LedgerGeneration

/-!
At any cut, separate the active cleanup stack from the frozen members
of each live root. A gap has a retained slot but no *live* root debt.
No division of main into a single construction and a single cleanup
phase is required.
-/

namespace Theseus.Ledger
open RollbackTrace

variable {b c : Book} {e : Event} {w v : List Event} {t : Ticket}
  {r : Root} {xs : List Root} {ms : List Ticket} {u : Option Ticket}

def identityOf (t : Ticket) := (t.addr,t.generation)

def Event.issue : Event → Option (Addr × Nat)
  | .adopted t | .registered t false => some (identityOf t)
  | .published a n => some (a,n)
  | _ => none

def Root.due (r : Root) : List Ticket :=
  if r.phase = .live then r.ticket :: r.members else []

def Book.queue (b : Book) : List Ticket :=
  b.members ++ b.roots.flatMap Root.due

private theorem exchange {α : Type} (l m r : List α) :
    (l ++ (m ++ r)).Perm (m ++ (l ++ r)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right r

theorem Move.conservation (mv : Move b e xs ms u) :
    (e.issue.toList ++ b.queue.map identityOf).Perm
      (e.entry.toList ++ (ms ++ xs.flatMap Root.due).map identityOf) := by
  cases mv with
  | temp | endOther => exact .refl _
  | adopt => simp [Event.issue,Event.entry,Book.queue]
  | fresh => simp [Book.queue,Root.due,Event.issue,Event.entry]
  | reserve eq ph nil | start eq ph nil =>
    simp [Book.queue,Root.due,Event.issue,Event.entry,eq,ph,nil]
  | retire eq ph nil =>
    rcases ph with ph|ph|ph <;> simp [Book.queue,Root.due,Event.issue,Event.entry,eq,ph,nil]
  | pop _ eq => simp [Book.queue,Event.issue,Event.entry,identityOf,eq]
  | exit _ nil eq ph =>
    simp [Book.queue,Root.due,Event.issue,Event.entry,identityOf,eq,ph,nil]
  | @destroy ls rs r eq ph nil =>
    simp only [Book.queue,eq,nil,List.flatMap_append,List.flatMap_cons,Event.issue,Event.entry,
      Root.due,ph,ite_true,Option.toList_none,Option.toList_some,List.nil_append,List.cons_append,
      List.map_append,List.map_cons]
    simp only [reduceCtorEq,↓reduceIte]
    have h := exchange ((ls.flatMap Root.due).map identityOf)
      (identityOf r.ticket :: r.members.map identityOf) ((rs.flatMap Root.due).map identityOf)
    exact h
  | @publish ls rs r eq ph =>
    simp only [Book.queue,eq,List.flatMap_append,List.flatMap_cons,Event.issue,Event.entry,
      Root.due,ph,ite_true,Option.toList_none,Option.toList_some,List.nil_append,List.cons_append,
      List.map_append,List.map_cons]
    simp only [reduceCtorEq,↓reduceIte]
    exact exchange (identityOf r.ticket :: b.members.map identityOf)
      ((ls.flatMap Root.due).map identityOf) ((rs.flatMap Root.due).map identityOf)

/-- No completed obligation disappears. This accounts for every
declaration, adoption and placement publication across an arbitrary
number of interleaved phases, including an interrupted final cleanup. -/
theorem replay_conservation (h : replay empty w = some b) :
    (w.filterMap Event.issue).Perm (b.queue.map identityOf ++ w.filterMap Event.entry) := by
  refine replay_induction (fun w b =>
    (w.filterMap Event.issue).Perm (b.queue.map identityOf ++ w.filterMap Event.entry))
    (.refl _) ?_ h
  intro w b e c ih step
  have perm := (post_sound step).1.conservation
  rw [List.filterMap_append,List.filterMap_append]
  have single (f : Event → Option (Addr × Nat)) : [e].filterMap f = (f e).toList := by
    simp [List.filterMap_cons]; cases f e <;> rfl
  rw [single,single]
  refine List.perm_append_comm.trans ((ih.append_left _).trans ?_)
  rw [← List.append_assoc]
  refine (perm.append_right _).trans ?_
  rw [List.append_assoc]
  rw [← List.append_assoc _ (List.filterMap Event.entry w)]
  exact List.perm_append_comm

theorem replay_normal (h : replay empty w = some b) {n : Int}
    (fin : valid b (.final (.normal n)) = true) :
    (w.filterMap Event.issue).Perm (w.filterMap Event.entry) ∧
    (w.filterMap Event.issue).Nodup ∧ (w.filterMap Event.entry).Nodup := by
  obtain ⟨roots,members,_⟩ := valid_normal fin
  have done : (w.filterMap Event.issue).Perm (w.filterMap Event.entry) := by
    simpa [Book.queue,roots,members] using replay_conservation h
  exact ⟨done,done.nodup_iff.mpr (replay_unique h),replay_unique h⟩


def Event.adoption : Event → Option Ticket
  | .adopted t => some t
  | _ => none

def Event.dispatch : Event → Option Ticket
  | .automatic t => some t
  | _ => none

/-- The maximal suffix of the history that adds members to the current
batch. The observer ignores intervening evaluation, including argument
choices, throws and handlers. -/
def Event.extending : Event → Bool
  | .adopted _ | .registered _ true => true
  | _ => false

def batch (w : List Event) : List Ticket :=
  (w.reverse.takeWhile Event.extending).filterMap Event.adoption

def Event.draining : Event → Bool
  | .automatic _ | .retired .. => true
  | _ => false

theorem replay_batch (h : replay empty w = some b) :
    (batch w).IsPrefix b.members := by
  refine replay_induction (fun w b => (batch w).IsPrefix b.members)
    ⟨[],rfl⟩ ?_ h
  intro w b e c ih step
  have mv := (post_sound step).1
  generalize c.roots = roots, c.members = members, c.pending = pen at mv
  cases mv with
  | temp => simpa [batch,List.takeWhile_cons,List.filterMap_cons,Event.extending,Event.adoption] using ih
  | adopt =>
    obtain ⟨tail,eq⟩ := ih
    exact ⟨tail,by simp [batch,List.takeWhile_cons,Event.extending,Event.adoption] at eq ⊢; exact eq⟩
  | _ => simp [batch,Event.extending]

theorem replay_build (h : replay b v = some c) (steps : ∀ e ∈ v, e.extending = true) :
    c.members = (v.filterMap Event.adoption).reverse ++ b.members ∧ c.roots = b.roots := by
  induction v generalizing b with
  | nil =>
    change some b = some c at h
    cases h; exact ⟨rfl,rfl⟩
  | cons e v ih =>
    obtain ⟨d,hd,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next,tail⟩ := List.forall_mem_cons.mp steps
    obtain ⟨members,roots⟩ := ih rest tail
    have mv := (post_sound hd).1
    generalize d.roots = rs, d.members = ms, d.pending = pen at mv members roots
    cases mv <;> try contradiction
    all_goals simp [members,roots,List.filterMap_cons,Event.adoption]

/-- At *every* fresh declaration or successful replacement, recover
the actual older obligations and both lexical neighbours. A successful
publication captures the entire member stack in place. -/
theorem replay_capture {a : Addr} {g : Nat} (h : replay empty (w ++ [e]) = some c)
    (pub : e.publication = some (a,g)) :
    ∃ b ls rs d, replay empty w = some b ∧
      c.roots = ls ++ ⟨⟨a,g,d⟩,.live,b.members⟩ :: rs ∧ c.members = [] ∧
      (batch w).IsPrefix b.members ∧
      ((e = .registered ⟨a,g,d⟩ false ∧ ls = [] ∧ rs = b.roots) ∨
       (e = .published a g ∧ ∃ old, b.roots = ls ++ ⟨⟨a,g,d⟩,.constructing,old⟩ :: rs)) := by
  obtain ⟨b,prior,step⟩ := replay_snoc h
  have mv := (post_sound step).1
  generalize c.roots = roots, c.members = members, c.pending = pen at mv
  cases mv <;> try contradiction
  · cases pub
    exact ⟨b,[],b.roots,_,prior,rfl,rfl,replay_batch prior,.inl ⟨rfl,rfl,rfl⟩⟩
  · rename_i ls rs r eq ph _
    cases pub
    refine ⟨b,ls,rs,_,prior,rfl,rfl,replay_batch prior,.inr ⟨rfl,r.members,?_⟩⟩
    rw [eq,← ph]

private theorem Move.draining (mv : Move b e xs ms u) (cleanup : e.draining = true) :
    e.dispatch.toList ++ (ms ++ xs.flatMap Root.due) = b.queue := by
  cases mv <;> try contradiction
  case retire eq ph nil _ =>
    rcases ph with ph|ph|ph <;> simp [Book.queue,eq,ph,Root.due,Event.dispatch,nil]
  case endOther => rfl
  case pop pen away eq => simp [Book.queue,eq,Event.dispatch]
  case exit nil eq ph => simp [Book.queue,eq,Event.dispatch,ph,nil,Root.due]

/-- Exact suffix equality after any amount of uninterrupted cleanup.
A terminal escape can leave a nonempty suffix. -/
theorem replay_drain (h : replay b v = some c) (steps : ∀ e ∈ v, e.draining = true) :
    v.filterMap Event.dispatch ++ c.queue = b.queue := by
  induction v generalizing b with
  | nil =>
    change some b = some c at h
    cases h
    rfl
  | cons e v ih =>
    obtain ⟨d,hd,rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨next,tail⟩ := List.forall_mem_cons.mp steps
    have eq := (post_sound hd).1.draining next
    change e.dispatch.toList ++ d.queue = _ at eq
    rw [← eq,← ih rest tail]
    cases he : e.dispatch <;> simp [he]


theorem Move.origin (mv : Move b e xs ms u) (mem : r ∈ xs) (live : r.phase = .live) :
    r ∈ b.roots ∨ (e.publication = some (identityOf r.ticket) ∧ r.members = b.members) := by
  cases mv with
  | temp | adopt | endOther | pop => exact .inl mem
  | exit _ _ eq _ => rw [eq]; exact .inl (.tail _ mem)
  | fresh =>
    rcases List.mem_cons.mp mem with rfl | old
    · exact .inr ⟨rfl,rfl⟩
    · exact .inl old
  | destroy eq | reserve eq | start eq | retire eq | publish eq =>
    rw [eq]
    rcases List.mem_append.mp mem with l | rest
    · exact .inl (List.mem_append.mpr (.inl l))
    rcases List.mem_cons.mp rest with rfl | tail
    · first | contradiction | exact .inr ⟨rfl,rfl⟩
    · exact .inl (List.mem_append.mpr (.inr (.tail _ tail)))

/-- Every live root points back to the actual cut where its particular
member stack was frozen. In particular it is impossible for a subsequent
change to another owner to append a new member to this stack. -/
def Captured (w : List Event) (r : Root) : Prop :=
  ∃ prior e rest b, w = prior ++ e :: rest ∧ replay empty prior = some b ∧
    Event.publication e = some (identityOf r.ticket) ∧ r.members = b.members

theorem replay_frozen (h : replay empty w = some b) :
    ∀ r ∈ b.roots, r.phase = .live → Captured w r := by
  refine (replay_induction (fun w b =>
    replay empty w = some b ∧ ∀ r ∈ b.roots, r.phase = .live → Captured w r)
    ⟨rfl,by simp [empty]⟩ ?_ h).2
  rintro w b e c ⟨prior,pre⟩ step
  refine ⟨by rw [replay_append,prior]; simp [replay,step],?_⟩
  intro r mem live
  rcases (post_sound step).1.origin mem live with old | ⟨pub,saved⟩
  · obtain ⟨u,p,v,d,eq,hu,hp,freeze⟩ := pre _ old live
    exact ⟨u,p,v ++ [e],d,by rw [eq,List.append_assoc]; rfl,hu,hp,freeze⟩
  · exact ⟨w,e,[],b,rfl,prior,pub,saved⟩

def Chronological (w : List Event) (ms : List Ticket) :=
  ms.Sublist (w.filterMap Event.adoption).reverse

theorem Chronological.snoc {ms : List Ticket} (h : Chronological w ms) (e : Event) :
    Chronological (w ++ [e]) ms := by
  unfold Chronological at *
  rw [List.filterMap_append]
  exact h.trans (List.sublist_append_left _ _).reverse

private theorem Move.stack (mv : Move b e xs ms u)
    (active : Chronological w b.members)
    (saved : ∀ r ∈ b.roots, r.phase = .live → Chronological w r.members) :
    Chronological (w ++ [e]) ms := by
  cases mv with
  | temp | endOther => exact active.snoc _
  | @adopt t => simpa [Chronological,Event.adoption] using active.cons_cons t
  | pop _ eq _ =>
    rw [eq] at active
    exact Chronological.snoc ((List.sublist_cons_self _ _).trans active) _
  | exit _ _ eq ph =>
    rw [eq] at saved
    exact (saved _ (.head _) ph).snoc _
  | destroy eq ph =>
    rw [eq] at saved
    exact (saved _ (List.mem_append.mpr (.inr (.head _))) ph).snoc _
  | _ => exact List.nil_sublist _

/-- There is no phase or shape hypothesis on the history. Regardless of
the number or nesting depth of owners, a younger adoption precedes an
older one in each stored tree and in the active rollback stack. -/
theorem replay_chronological (h : replay empty w = some b) :
    Chronological w b.members ∧
    ∀ r ∈ b.roots, r.phase = .live → Chronological w r.members := by
  refine replay_induction (fun w b => Chronological w b.members ∧
    ∀ r ∈ b.roots, r.phase = .live → Chronological w r.members)
    ⟨.slnil,by simp [empty]⟩ ?_ h
  rintro w b e c ⟨active,saved⟩ step
  have mv := (post_sound step).1
  refine ⟨mv.stack active saved,?_⟩
  intro r mem live
  rcases mv.origin mem live with old | ⟨_,eq⟩
  · exact (saved _ old live).snoc _
  · rw [eq]; exact active.snoc _

/-- Retrieve the captured list when a lexical root enters, including
after any number of intervening declarations, repairs and exits.
During the subsequent uninterrupted cleanup, the entire list precedes
all older trees. -/
theorem replay_root_cleanup {d : Book}
    (h : replay empty (w ++ [.automatic t]) = some c)
    (prior : replay empty w = some b) (root : b.members = [])
    (rest : replay c v = some d) (drain : ∀ e ∈ v, e.draining = true) :
    b.roots = ⟨t,.live,c.members⟩ :: c.roots ∧
    t.generation = reservations w t.addr ∧ latest w t.addr = some t.generation ∧
    Captured w ⟨t,.live,c.members⟩ ∧ Chronological w c.members ∧
    v.filterMap Event.dispatch ++ d.queue = c.members ++ c.roots.flatMap Root.due := by
  obtain ⟨x,hx,_,choice⟩ := replay_latest h
  rw [prior] at hx
  cases hx
  rcases choice with ⟨mem,_⟩ | ⟨_,roots,gen,pub⟩
  · rw [root] at mem; contradiction
  have head : (⟨t,.live,c.members⟩ : Root) ∈ b.roots := by rw [roots]; exact .head _
  exact ⟨roots,gen,pub,replay_frozen prior _ head rfl,
    (replay_chronological prior).2 _ head rfl,replay_drain rest drain⟩

end Theseus.Ledger
