import Theseus.Owned
import Theseus.LedgerProof

/-! Connect each lexical obligation to its actual storage tree. The
saved members must be *exactly* the record descendants when the tree
is live. A local closure check at each listed block suffices even for
arbitrary nesting. A reserved child cannot be skipped by its parent. -/

namespace Theseus.Owned
open Lifetime RollbackTrace

def ids (r : Ledger.Root) : List Nat := r.members.map (·.addr.block)

def Saved (m : Memory) (r : Ledger.Root) (t : Ticket) : Prop :=
  t.addr.index = 0 ∧ t.addr.block ≠ r.ticket.addr.block ∧
  Owns m r.ticket.addr.block t.addr.block ∧ t.Eligible m ∧
  ∃ x, m.blocks[t.addr.block]? = some (some x) ∧ IsRecord x

/-- A strict descendant of a published tree is live. All record
descendants have been transferred, including empty record members. -/
def Covered (m : Memory) (r : Ledger.Root) (i : Nat) : Prop :=
  ∃ c, m.blocks[i]? = some (some c) ∧ c.storage = .member ∧ c.phase = .live ∧
    (IsRecord c → i ∈ ids r)

/-- The lexical entry persists when a root is being replaced. Its
member obligations are frozen only during a live generation. -/
structure Roster (m : Memory) (r : Ledger.Root) : Prop where
  root : Root m r.ticket.addr.block
  index : r.ticket.addr.index = 0
  registration : entries m r.ticket.addr.block = [r.ticket.dtor]
  unique : (ids r).Nodup
  inactive : r.phase ≠ .live → r.members = []
  saved : ∀ t ∈ r.members, Saved m r t
  coverage : r.phase = .live → ∀ j, Contained m r.ticket.addr.block j →
    j ≠ r.ticket.addr.block → Covered m r j
  refs : r.phase = .live → ∀ j, Contained m r.ticket.addr.block j →
    ∀ x, m.blocks[j]? = some (some x) → ∀ f ∈ x.fields, f.isRef = true →
      ∃ a, f.binding = some a ∧ External m a

def Rosters (m : Memory) (b : Ledger.Book) : Prop :=
  ∀ r ∈ b.roots, Roster m r

def children (m : Memory) (r : Ledger.Root) (x : Block) : Bool :=
  x.fields.all fun f =>
    f.binding.any fun a => f.isRef || m.blocks[a.block]?.join.any fun c =>
      decide (c.storage = .member) && decide (c.phase = .live) &&
      (!record c || (ids r).contains a.block)

def saved (m : Memory) (r : Ledger.Root) (t : Ticket) : Bool :=
  t.addr.index == 0 && t.addr.block != r.ticket.addr.block &&
  anchor m m.blocks.size t.addr.block == r.ticket.addr.block &&
  Ledger.checkMember m t &&
  m.blocks[t.addr.block]?.join.any fun c => record c && children m r c

def roster (m : Memory) (r : Ledger.Root) : Bool :=
  r.ticket.addr.index == 0 && entries m r.ticket.addr.block == [r.ticket.dtor] &&
  m.blocks[r.ticket.addr.block]?.join.any fun x =>
    record x && decide (x.storage = .auto) &&
    if r.phase = .live then
      decide (ids r).Nodup && children m r x && r.members.all (saved m r)
    else r.members.isEmpty

def rosters (m : Memory) (b : Ledger.Book) : Bool := b.roots.all (roster m)

variable {m : Memory} {b : Ledger.Book} {r : Ledger.Root} {t : Ticket}
  {i j : Nat} {x : Block}

private theorem covered_child (ok : children m r x = true)
    (edge : FieldLink x.fields i) : Covered m r i := by
  obtain ⟨f,mem,a,bind,ref,rfl⟩ := edge
  have h := List.all_eq_true.mp ok f mem
  simp [bind,ref,Option.any_eq_true,Option.join_eq_some_iff] at h
  obtain ⟨c,hc,⟨kind,phase⟩,existsId⟩ := h
  refine ⟨c,hc,kind,phase,fun rec' => ?_⟩
  exact existsId.resolve_left (by simp [rec'])

private theorem saved_sound (root : Root m r.ticket.addr.block)
    (ok : saved m r t = true) :
    Saved m r t ∧ ∃ x, m.blocks[t.addr.block]? = some (some x) ∧ children m r x = true := by
  simp only [saved,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Option.any_eq_true,
    Option.join_eq_some_iff,record_iff] at ok
  obtain ⟨⟨⟨⟨ix,ne⟩,path⟩,valid⟩,c,hc,ty,check⟩ := ok
  have ready : t.Eligible m := by
    simpa only [Ticket.Eligible,Ledger.checkMember,Option.any_eq_true,Option.join_eq_some_iff,
      decide_eq_true_eq] using valid
  exact ⟨⟨ix,ne,⟨root,by rw [← path]; exact anchored m _ _⟩,ready,_,hc,ty⟩,_,hc,check⟩

private theorem covered_children (fm : Forest m) (all : r.members.all (saved m r) = true)
    (root : Root m r.ticket.addr.block)
    (covered : Covered m r i) (present : m.blocks[i]? = some (some x)) :
    children m r x = true := by
  obtain ⟨c,hc,kind,_,ticket⟩ := covered
  rw [present] at hc; cases hc
  by_cases ty : IsRecord x
  · obtain ⟨t,mem,rfl⟩ := List.mem_map.mp (ticket ty)
    obtain ⟨_,_,ht,check⟩ := saved_sound root (List.all_eq_true.mp all _ mem)
    rw [present] at ht
    cases ht
    exact check
  · simp [children,(fm _ _ present (.inr kind)).scalar ty]

private theorem cover_path (fm : Forest m) (all : r.members.all (saved m r) = true)
    (root : Root m r.ticket.addr.block)
    (here : Covered m r i) (path : Contained m i j) : Covered m r j := by
  induction path with
  | self => exact here
  | field present edge _ ih =>
    exact ih (covered_child (covered_children fm all root here present) edge)

theorem roster_sound (fm : Forest m) (ok : roster m r = true) : Roster m r := by
  simp only [roster,Bool.and_eq_true,beq_iff_eq,Option.any_eq_true,Option.join_eq_some_iff,
    record_iff,decide_eq_true_eq] at ok
  obtain ⟨⟨ix,entry⟩,x,hx,⟨ty,kind⟩,rest⟩ := ok
  have root : Root m r.ticket.addr.block := ⟨x,hx,ty,kind⟩
  split at rest
  · rename_i live
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at rest
    obtain ⟨⟨unique,first⟩,all⟩ := rest
    have cover : ∀ j, Contained m r.ticket.addr.block j →
        j ≠ r.ticket.addr.block → Covered m r j := by
      intro j path ne
      cases path with
      | self => contradiction
      | field found edge tail =>
        rw [hx] at found; cases found
        exact cover_path fm (List.all_eq_true.mpr all) root (covered_child first edge) tail
    refine ⟨root,ix,entry,unique,by simp [live],fun t mem => (saved_sound root (all t mem)).1,
      fun _ => cover,?_⟩
    intro _ j path y hy f mem ref
    have checked : children m r y = true := by
      by_cases eq : j = r.ticket.addr.block
      · subst j; rw [hx] at hy; cases hy; exact first
      · exact covered_children fm (List.all_eq_true.mpr all) root (cover _ path eq) hy
    obtain ⟨a,bind,_⟩ := (Option.any_eq_true _ _).mp (List.all_eq_true.mp checked _ mem)
    obtain ⟨_,hc,tr,_⟩ := fm.descendant path hx (.inl ty)
    rw [hy] at hc; cases hc
    exact ⟨a,bind,(fm _ _ hy tr).refs _ mem ref a bind⟩
  · rename_i inactive
    have none := List.isEmpty_iff.mp rest
    exact ⟨root,ix,entry,by simp [ids,none],fun _ => none,by simp [none],
      fun live => (inactive live).elim,fun live => (inactive live).elim⟩

theorem rosters_sound (fm : Forest m) (ok : rosters m b = true) : Rosters m b :=
  fun _ mem => roster_sound fm (List.all_eq_true.mp ok _ mem)

/-- The same concrete generation is used by the store, the member
ticket and its enclosing lexical ticket, irrespective of past failures. -/
theorem Roster.current (ro : Roster m r) (fm : Forest m)
    (present : r.Present m) (mem : t ∈ r.members) :
    t.generation = r.ticket.generation ∧ t.Eligible m ∧
    Owns m r.ticket.addr.block t.addr.block := by
  obtain ⟨_,_,owned,eligible,_⟩ := ro.saved _ mem
  obtain ⟨_,hx,ty,_⟩ := ro.root
  obtain ⟨_,hc,_,gen⟩ := fm.descendant owned.2 hx (.inl ty)
  obtain ⟨_,hb,_,_,rootGen,_⟩ := present.1
  rw [hx] at hb; cases hb
  refine ⟨?_,eligible,owned⟩
  obtain ⟨_,he,_,_,memberGen,_⟩ := eligible
  rw [hc] at he; cases he
  exact memberGen.symm.trans (gen.trans rootGen)

/-- Both directions at an arbitrary proper descendant. Even a scalar
slot must have become live, but only a record has a saved action. -/
theorem Roster.complete (ro : Roster m r) (fm : Forest m)
    (present : r.Present m) (live : r.phase = .live)
    (path : Contained m r.ticket.addr.block j) (proper : j ≠ r.ticket.addr.block) :
    ∃ c, m.blocks[j]? = some (some c) ∧ c.storage = .member ∧ c.phase = .live ∧
      c.generation = r.ticket.generation ∧
      (IsRecord c ↔ ∃ t ∈ r.members, t.addr = ⟨j,0⟩ ∧
        t.generation = c.generation ∧ c.destructor = some t.dtor) := by
  obtain ⟨c,hc,storage,phase,recorded⟩ := ro.coverage live _ path proper
  obtain ⟨_,hx,ty,_⟩ := ro.root
  obtain ⟨_,hb,_,_,rootGen,_⟩ := present.1
  rw [hx] at hb; cases hb
  obtain ⟨_,hd,_,gen⟩ := fm.descendant path hx (.inl ty)
  rw [hc] at hd; cases hd
  refine ⟨c,hc,storage,phase,gen.trans rootGen,?_⟩
  constructor
  · intro rec'
    obtain ⟨t,mem,rfl⟩ := List.mem_map.mp (recorded rec')
    obtain ⟨ix,_,_,⟨_,found,_,_,same,name,_⟩,_⟩ := ro.saved t mem
    rw [hc] at found; cases found
    exact ⟨t,mem,by rw [← ix],same.symm,name⟩
  · rintro ⟨t,mem,addr,_⟩
    obtain ⟨_,_,_,_,_,found,tag⟩ := ro.saved t mem
    rw [addr,hc] at found
    cases found
    exact tag

end Theseus.Owned
