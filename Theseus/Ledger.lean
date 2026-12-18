import Theseus.LedgerEvent

/-! A local protocol for nontrivial ordinary records. A root's position
belongs to the declaration. Explicit destruction moves only its members
to the active stack. The slot, even when empty, remains between precisely
the same neighbours. A failed initializer cannot publish a slot. -/

namespace Theseus.Ledger
open RollbackTrace

structure Root where
  ticket : Ticket
  phase : Phase
  members : List Ticket := []
  deriving Repr, DecidableEq

structure Book where
  roots : List Root := []
  members : List Ticket := []
  pending : Option Ticket := none
  entered : List (Addr × Nat) := []
  deriving Repr, DecidableEq

def empty : Book := {}

/-- An edit selects one root and keeps both sides of the zipper. -/
def locate (a : Addr) : List Root → Option (List Root × Root × List Root)
  | [] => none
  | r :: rs =>
    if r.ticket.addr = a then some ([],r,rs)
    else (locate a rs).map fun (ls,x,ys) => (r :: ls,x,ys)

def Book.focus (b : Book) (a : Addr) (f : Root → Option (Root × List Ticket)) :
    Option Book := do
  let (ls,r,rs) ← locate a b.roots
  let (x,ms) ← f r
  return {b with roots := ls ++ x :: rs, members := ms}

/-- A member registers temporarily, then transfers once to its parent.
A completed parent is newer than all its descendants. In particular
adoption at any depth pushes in front of the older siblings. -/
def advance (b : Book) : Event → Option Book
  | .registered t true =>
    if b.pending.isNone then some {b with pending := some t} else none
  | .adopted t =>
    if b.pending = some t then some {b with pending := none, members := t :: b.members} else none
  | .registered t false =>
    if t.generation = 0 ∧ b.pending = none ∧ locate t.addr b.roots = none ∧
        b.entered.any (fun j => decide (j.1 = t.addr)) = false then
      some {b with roots := ⟨t,.live,b.members⟩ :: b.roots, members := []}
    else none
  | .explicit a g =>
    b.focus a fun r =>
      if r.phase = .live ∧ r.ticket.generation = g ∧ b.members = [] ∧ b.pending = none then
        some ({r with phase := .destroying, members := []}, r.members)
      else none
  | .reserved a g =>
    b.focus a fun r =>
      if r.phase = .ended ∧ g = r.ticket.generation + 1 ∧ b.members = [] ∧ b.pending = none then
        some ({r with phase := .reserved, ticket.generation := g}, [])
      else none
  | .started a g =>
    b.focus a fun r =>
      if r.phase = .reserved ∧ g = r.ticket.generation ∧ b.members = [] ∧ b.pending = none then
        some ({r with phase := .constructing}, [])
      else none
  | .published a g =>
    b.focus a fun r =>
      if r.phase = .constructing ∧ g = r.ticket.generation ∧ b.pending = none then
        some ({r with phase := .live, members := b.members}, [])
      else none
  | .retired a g =>
    if (locate a b.roots).isNone then some b else
    b.focus a fun r =>
      if (r.phase = .reserved ∨ r.phase = .constructing ∨ r.phase = .destroying) ∧
          g = r.ticket.generation ∧ b.members = [] ∧ b.pending = none then
        some ({r with phase := .ended}, [])
      else none
  | .automatic t =>
    if b.pending.isSome then none else
    match b.members with
    | m :: ms =>
      if t = m ∧ locate t.addr b.roots = none then some {b with members := ms} else none
    | [] =>
      match b.roots with
      | [] => none
      | r :: rs =>
        if t = r.ticket ∧ r.phase = .live then
          some {b with roots := rs, members := r.members}
        else none

def Event.entry : Event → Option (Addr × Nat)
  | .automatic t => some (t.addr,t.generation)
  | .explicit a g => some (a,g)
  | _ => none

def post (b : Book) (e : Event) : Option Book := do
  let c ← advance b e
  match e.entry with
  | none => some c
  | some k => if b.entered.any (fun j => decide (j = k)) then none else some {c with entered := k :: b.entered}

def replay (b : Book) (word : List Event) : Option Book := word.foldlM post b

def update (b : Book) (s t : State) : Option Book := replay b (observe s t)

/-- The physical registration order. A consumed registration can remain
in its scope until expire, so only waiting actions are required here. -/
def exits (m : Memory) : List (Addr × String) :=
  m.scopes.flatMap fun s => s.exits.filterMap fun
    | (d,.loc a) => some (a,d)
    | _ => none

def checkMember (m : Memory) (t : Ticket) : Bool :=
  m.blocks[t.addr.block]?.join.any fun x =>
    decide (x.storage = .member ∧ x.phase = .live ∧ x.generation = t.generation ∧
      x.destructor = some t.dtor ∧ t.dtor.isEmpty = false ∧ t.addr.block ≠ 0)

def checkRoot (m : Memory) (r : Root) : Bool :=
  (m.blocks[r.ticket.addr.block]?.join.any fun x =>
    decide (x.storage = .auto ∧ x.phase = r.phase ∧ x.generation = r.ticket.generation ∧
      x.localDecl ≠ none ∧ r.ticket.dtor.isEmpty = false ∧ r.ticket.addr.block ≠ 0)) &&
  r.members.all (checkMember m)

def Book.registrations (b : Book) : List (Addr × String) :=
  (b.pending.toList.map fun t => (t.addr,t.dtor)) ++
  b.roots.map fun r => (r.ticket.addr,r.ticket.dtor)

def checkPending (m : Memory) : Option Ticket → Bool
  | none => true
  | some t => m.blocks[t.addr.block]?.join.any fun x =>
    decide (x.storage = .member ∧ x.phase = .live ∧ x.generation = t.generation ∧
      x.destructor = none ∧ t.dtor.isEmpty = false ∧ t.addr.block ≠ 0)

def valid (b : Book) : State → Bool
  | .live _ _ m =>
    decide (b.registrations.Sublist (exits m)) &&
    b.roots.all (checkRoot m) && b.members.all (checkMember m) && checkPending m b.pending
  | .final (.normal _) => b.roots.isEmpty && b.members.isEmpty && b.pending.isNone
  | .final (.terminated _) => true
  | .final (.fault _) => false

end Theseus.Ledger
