import Theseus.Ledger

/-!
Soundness of individual ledger updates. The rules mention only the
incoming obligations and the event just observed. A focused rule
displays both unaffected sides of the lexical order explicitly.
-/

namespace Theseus.Ledger
open RollbackTrace

variable {b c : Book} {e : Event} {w v : List Event} {a : Addr} {g : Nat}
  {t : Ticket} {m : Memory} {k : Code} {vs : Stack}

theorem replay_append (b : Book) (w v : List Event) :
    replay b (w ++ v) = (replay b w).bind (fun c => replay c v) :=
  List.foldlM_append

theorem replay_snoc (h : replay b (w ++ [e]) = some c) :
    ∃ d, replay b w = some d ∧ post d e = some c := by
  simpa [replay, List.foldlM_append, List.foldlM_cons, Option.bind_eq_some_iff] using h

theorem replay_induction (P : List Event → Book → Prop)
    (init : P [] empty)
    (next : ∀ w b e c, P w b → post b e = some c → P (w ++ [e]) c)
    (h : replay empty w = some b) : P w b := by
  rw [← List.reverse_reverse w] at h ⊢
  generalize w.reverse = l at h ⊢
  induction l generalizing b with
  | nil =>
    change some empty = some b at h
    cases h
    exact init
  | cons e w ih =>
    rw [List.reverse_cons] at h ⊢
    obtain ⟨d, hd, step⟩ := replay_snoc h
    exact next w.reverse d e b (ih hd) step

def Root.Present (m : Memory) (r : Root) : Prop :=
  (∃ x, m.blocks[r.ticket.addr.block]? = some (some x) ∧ x.storage = .auto ∧ x.phase = r.phase ∧
    x.generation = r.ticket.generation ∧ x.localDecl ≠ none ∧
    r.ticket.dtor.isEmpty = false ∧ r.ticket.addr.block ≠ 0) ∧
  Ready m r.members

def Temporary (m : Memory) (t : Ticket) : Prop :=
  ∃ x, m.blocks[t.addr.block]? = some (some x) ∧ x.storage = .member ∧ x.phase = .live ∧
    x.generation = t.generation ∧ x.destructor = none ∧ t.dtor.isEmpty = false ∧ t.addr.block ≠ 0

structure Present (b : Book) (m : Memory) : Prop where
  registered : b.registrations.Sublist (exits m)
  roots : ∀ r ∈ b.roots, r.Present m
  ready : Ready m b.members
  temporary : ∀ t, b.pending = some t → Temporary m t

private theorem check_ready {xs : List Ticket} (h : xs.all (checkMember m) = true) :
    Ready m xs := by
  simpa only [List.all_eq_true, checkMember, Option.any_eq_true,
    Option.join_eq_some_iff, decide_eq_true_eq, Ticket.Eligible, Ready] using h

theorem valid_live (h : valid b (.live k vs m) = true) : Present b m := by
  simp only [valid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨registered, roots⟩,ready⟩,temp⟩ := h
  refine ⟨registered, ?_, check_ready (List.all_eq_true.mpr ready), ?_⟩
  · intro r hr
    have ok := roots _ hr
    simp only [checkRoot, Bool.and_eq_true, Option.any_eq_true, Option.join_eq_some_iff,
      decide_eq_true_eq] at ok
    exact ⟨ok.1,check_ready ok.2⟩
  · intro t eq
    simpa only [eq, checkPending, Option.any_eq_true, Option.join_eq_some_iff,
      decide_eq_true_eq, Temporary] using temp

theorem valid_normal {n : Int} (h : valid b (.final (.normal n)) = true) :
    b.roots = [] ∧ b.members = [] ∧ b.pending = none := by
  simpa [valid, and_assoc] using h

theorem locate_some {ls rs : List Root} {r : Root} {xs : List Root}
    (h : locate a xs = some (ls,r,rs)) : xs = ls ++ r :: rs ∧ r.ticket.addr = a := by
  induction xs generalizing ls with
  | nil => contradiction
  | cons x xs ih =>
    simp only [locate] at h
    split at h
    · cases h; exact ⟨rfl, by assumption⟩
    · obtain ⟨⟨ys,y,zs⟩,hy,e⟩ := Option.map_eq_some_iff.mp h
      cases e
      obtain ⟨rfl,rfl⟩ := ih hy
      exact ⟨rfl,rfl⟩

theorem locate_none {xs : List Root} (h : locate a xs = none) :
    ∀ r ∈ xs, r.ticket.addr ≠ a := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [locate] at h
    split at h
    · contradiction
    · exact List.forall_mem_cons.mpr ⟨by assumption, ih (by simpa using h)⟩

/-- One declarative event, including the transient lexical obligation,
the stack used for rollback, and the ordered list of retained slots. -/
inductive Move (b : Book) : Event → List Root → List Ticket → Option Ticket → Prop where
  | temp {t : Ticket} : b.pending = none →
      Move b (.registered t true) b.roots b.members (some t)
  | adopt {t : Ticket} : b.pending = some t →
      Move b (.adopted t) b.roots (t :: b.members) none
  | fresh {t : Ticket} : t.generation = 0 → b.pending = none →
      (∀ r ∈ b.roots, r.ticket.addr ≠ t.addr) →
      (∀ j ∈ b.entered, j.1 ≠ t.addr) →
      Move b (.registered t false) (⟨t,.live,b.members⟩ :: b.roots) [] b.pending
  | destroy {r : Root} : b.roots = ls ++ r :: rs → r.phase = .live →
      b.members = [] → b.pending = none →
      Move b (.explicit r.ticket.addr r.ticket.generation)
        (ls ++ {r with phase := .destroying, members := []} :: rs) r.members b.pending
  | reserve {r : Root} : b.roots = ls ++ r :: rs → r.phase = .ended →
      b.members = [] → b.pending = none →
      Move b (.reserved r.ticket.addr (r.ticket.generation + 1))
        (ls ++ {r with phase := .reserved, ticket.generation := r.ticket.generation + 1} :: rs)
        [] b.pending
  | start {r : Root} : b.roots = ls ++ r :: rs → r.phase = .reserved →
      b.members = [] → b.pending = none →
      Move b (.started r.ticket.addr r.ticket.generation)
        (ls ++ {r with phase := .constructing} :: rs) [] b.pending
  | publish {r : Root} : b.roots = ls ++ r :: rs → r.phase = .constructing →
      b.pending = none →
      Move b (.published r.ticket.addr r.ticket.generation)
        (ls ++ {r with phase := .live, members := b.members} :: rs) [] b.pending
  | retire {r : Root} : b.roots = ls ++ r :: rs →
      (r.phase = .reserved ∨ r.phase = .constructing ∨ r.phase = .destroying) →
      b.members = [] → b.pending = none →
      Move b (.retired r.ticket.addr r.ticket.generation)
        (ls ++ {r with phase := .ended} :: rs) [] b.pending
  | endOther {a : Addr} {g : Nat} : (∀ r ∈ b.roots, r.ticket.addr ≠ a) →
      Move b (.retired a g) b.roots b.members b.pending
  | pop {t : Ticket} : b.pending = none → b.members = t :: ms → (∀ r ∈ b.roots, r.ticket.addr ≠ t.addr) →
      Move b (.automatic t) b.roots ms b.pending
  | exit {r : Root} : b.pending = none → b.members = [] → b.roots = r :: rs →
      r.phase = .live → Move b (.automatic r.ticket) rs r.members b.pending

private theorem focus_ok {f : Root → Option (Root × List Ticket)}
    (h : b.focus a f = some c) :
    ∃ ls r rs x ms, b.roots = ls ++ r :: rs ∧ r.ticket.addr = a ∧ f r = some (x,ms) ∧
        c = {b with roots := ls ++ x :: rs, members := ms} := by
  obtain ⟨⟨ls,r,rs⟩,hl,h'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨x,ms⟩,hf,eq⟩ := Option.bind_eq_some_iff.mp h'
  cases eq
  exact ⟨_,_,_,_,_,(locate_some hl).1,(locate_some hl).2,hf,rfl⟩

theorem advance_sound (h : advance b e = some c) :
    Move b e c.roots c.members c.pending ∧ c.entered = b.entered := by
  cases e with
  | registered t member =>
    cases member <;> simp only [advance] at h <;> split at h <;> try contradiction
    · rename_i ok
      obtain ⟨gen,pen,loc,fresh⟩ := ok
      simp at fresh
      cases h
      exact ⟨.fresh gen pen (locate_none loc) (fun j hj => fresh _ _ hj), rfl⟩
    · cases h; exact ⟨.temp (by simpa using ‹b.pending.isNone = true›),rfl⟩
  | adopted t =>
    simp only [advance] at h
    split at h
    · cases h; exact ⟨.adopt (by assumption), rfl⟩
    · contradiction
  | automatic t =>
    simp only [advance] at h
    split at h
    · contradiction
    rename_i ok
    simp at ok
    split at h
    · rename_i m ms eq
      split at h
      · rename_i pair
        obtain ⟨rfl,loc⟩ := pair
        cases h
        exact ⟨.pop ok eq (locate_none loc),rfl⟩
      · contradiction
    · split at h
      · contradiction
      · split at h
        · rename_i pair
          cases h
          obtain ⟨rfl,live⟩ := pair
          exact ⟨.exit ok (by assumption) (by assumption) live,rfl⟩
        · contradiction
  | retired a g =>
    simp only [advance] at h
    split at h
    · rename_i gone
      cases h
      exact ⟨.endOther (locate_none (by simpa using gone)),rfl⟩
    · obtain ⟨ls,r,rs,x,ms,roots,rfl,hf,rfl⟩ := focus_ok h
      split at hf
      · rename_i ok
        obtain ⟨ph,rfl,mem,pen⟩ := ok
        cases hf
        exact ⟨.retire roots ph mem pen,rfl⟩
      · contradiction
  | explicit a g | reserved a g | started a g | published a g =>
    simp only [advance] at h
    obtain ⟨ls,r,rs,x,ms,roots,rfl,hf,rfl⟩ := focus_ok h
    split at hf
    · rename_i ok
      cases hf
      first
        | obtain ⟨ph,rfl,mem,pen⟩ := ok
          first
            | exact ⟨.destroy roots ph mem pen,rfl⟩
            | exact ⟨.reserve roots ph mem pen,rfl⟩
            | exact ⟨.start roots ph mem pen,rfl⟩
        | obtain ⟨ph,rfl,pen⟩ := ok
          exact ⟨.publish roots ph pen,rfl⟩
    · contradiction


theorem post_sound (h : post b e = some c) :
    Move b e c.roots c.members c.pending ∧
    c.entered = e.entry.toList ++ b.entered ∧
    (∀ j, e.entry = some j → j ∉ b.entered) := by
  obtain ⟨d,hd,h'⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨mv,eq⟩ := advance_sound hd
  cases ee : e.entry with
  | none =>
    rw [ee] at h'
    cases h'
    exact ⟨mv, eq, by simp⟩
  | some x =>
    rw [ee] at h'
    simp only at h'
    split at h'
    · contradiction
    · rename_i fresh
      cases h'
      refine ⟨mv,rfl,?_⟩
      rintro j eq mem
      cases eq
      exact fresh (List.any_eq_true.mpr ⟨_,mem,decide_eq_true rfl⟩)

/-- Entry identity has no destructor-name component. Even entries by
different names could not destroy the same lifetime twice. -/
theorem replay_entries (h : replay empty w = some b) :
    b.entered = (w.filterMap Event.entry).reverse ∧ b.entered.Nodup := by
  refine replay_induction (fun w b =>
    b.entered = (w.filterMap Event.entry).reverse ∧ b.entered.Nodup)
    ⟨rfl,.nil⟩ ?_ h
  rintro w b e c ⟨he,nd⟩ step
  obtain ⟨_,eq,fresh⟩ := post_sound step
  rw [eq,List.filterMap_append,List.reverse_append]
  cases hx : e.entry with
  | none => simpa [hx] using And.intro he nd
  | some x => exact ⟨by simp [hx,he], List.nodup_cons.mpr ⟨fresh _ hx,nd⟩⟩

theorem replay_unique (h : replay empty w = some b) :
    (w.filterMap Event.entry).Nodup := by
  obtain ⟨eq,nd⟩ := replay_entries h
  rw [eq,List.Nodup,List.pairwise_reverse] at nd
  exact nd.imp (fun ne => Ne.symm ne)

def Root.slot (r : Root) := (r.ticket.addr,r.ticket.dtor)

/-- The projected lexical stack ignores member actions. A member
address cannot match any outstanding declaration. A replacement never
changes the list, even during a gap. -/
def lexical (xs : List (Addr × String)) : Event → List (Addr × String)
  | .registered x false => (x.addr,x.dtor) :: xs
  | .automatic x => if xs.head?.map Prod.fst = some x.addr then xs.tail else xs
  | _ => xs

theorem Move.slots {xs : List Root} {ms : List Ticket} {u : Option Ticket}
    (h : Move b e xs ms u) : xs.map Root.slot = lexical (b.roots.map Root.slot) e := by
  cases h with
  | temp | adopt | fresh | endOther => rfl
  | destroy eq | reserve eq | start eq | publish eq | retire eq =>
    simp [eq,lexical,Root.slot]
  | @pop t _ _ _ away =>
    cases eq : b.roots with
    | nil => rfl
    | cons x xs =>
      have ne := away x (by simp [eq])
      simp [lexical, Root.slot, ne]
  | exit _ _ eq _ => simp [lexical,eq,Root.slot]

theorem replay_order (h : replay empty w = some b) :
    b.roots.map Root.slot = w.foldl lexical [] := by
  refine replay_induction (fun w b => b.roots.map Root.slot = w.foldl lexical []) rfl ?_ h
  intro w b e c ih step
  rw [(post_sound step).1.slots,ih,List.foldl_append]
  rfl

theorem replay_dispatch (h : replay empty (w ++ [.automatic t]) = some c) :
    ∃ b, replay empty w = some b ∧ b.pending = none ∧
      ((b.members = t :: c.members ∧ c.roots = b.roots) ∨
       (b.members = [] ∧ b.roots = ⟨t,.live,c.members⟩ :: c.roots)) := by
  obtain ⟨b,prior,step⟩ := replay_snoc h
  obtain ⟨mv,_⟩ := post_sound step
  refine ⟨b,prior,?_⟩
  generalize er : c.roots = roots, em : c.members = members, ep : c.pending = pend at mv
  cases mv with
  | pop p eq _ => exact ⟨p,.inl ⟨eq,rfl⟩⟩
  | exit p eq hr ph =>
    refine ⟨p,.inr ⟨eq,?_⟩⟩
    rw [hr,← ph]

end Theseus.Ledger
