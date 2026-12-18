import Theseus.LifetimeOrder
import Theseus.LifetimeGraph

/-! The abstract machine remembers one debt per successful publication or
transfer. A debt includes the *entire* expected live block. The top-level
declaration is registered lexically, while members have transferred names. -/
namespace Theseus.Lifetime
open RollbackTrace

structure Debt where
  addr : Addr
  dtor : String
  block : Block

def Debt.ticket (x : Debt) : Ticket := ⟨x.addr, x.block.generation, x.dtor⟩

def Debt.Valid (x : Debt) : Prop :=
  x.addr.block ≠ 0 ∧ x.addr.index = 0 ∧ x.dtor.isEmpty = false ∧
  x.block.phase = .live ∧ x.block.generation = 0 ∧ x.block.size = 1 ∧
  ((x.block.storage = .member ∧ x.block.destructor = some x.dtor ∧
    ∃ j off, x.block.position = some (j, off) ∧ j < x.addr.block) ∨
   (x.block.storage = .auto ∧ x.block.destructor = none ∧ x.block.position = none))

abbrev Queue := List Debt
def ids (q : Queue) := q.map (fun x => x.addr.block)
def tickets (q : Queue) := q.map Debt.ticket

structure Pending (m : Memory) (q : Queue) : Prop where
  distinct : (ids q).Nodup
  valid : ∀ x ∈ q, x.Valid
  get : ∀ x ∈ q, m.blocks[x.addr.block]? = some (some x.block)

def Protect (q : Queue) (s : State) : Prop :=
  ∃ k vs m, s = .live k vs m ∧ Pending m q ∧ Heap m

def abort : Outcome := .terminated "exception escaped cleanup during unwinding"

/-- An administrative step cannot hide a destructor call or a transfer.
Record instructions that are silent in the event projection still have
storage preconditions and postconditions in the protocol. -/
def Quiet (s t : State) : Prop :=
  match s with
  | .live [] _ m => NoRecords m
  | .live (.destroy .. :: _) .. | .live (.initField .. :: _) .. => False
  | .live (.throwValue .. :: .drop :: .endCall .. :: _) .. => False
  | .live (.construct i _ _ :: k) _ m =>
      ∃ a b k' vs' out c,
        recordDestination m k = .ok (some a) ∧
        m.blocks[a.block]? = some (some b) ∧ b.phase = .reserved ∧ b.ty = some i.ty ∧
        t = .live k' vs' out ∧ out.blocks[a.block]? = some (some c) ∧
        c.phase = .constructing ∧ c.generation = b.generation ∧
        c.storage = b.storage ∧ c.position = b.position ∧ c.destructor = none
  | .live (.register d obj :: k) vs m =>
      ∃ a b out i dest f rest scope ss,
        obj = .loc a ∧ m.blocks[a.block]? = some (some b) ∧ b.phase = .constructing ∧
        b.storage = .member ∧ b.destructor = none ∧
        k = .initField i dest f :: rest ∧ t = .live k (.loc a :: vs) out ∧
        out.blocks[a.block]? = some (some {b with phase := .live, scalarPrefix := none}) ∧
        out.scopes = scope :: ss ∧ (d, Value.loc a) ∈ scope.exits
  | .live (.destroyMembers obj :: _) _ m | .live (.endObject obj :: _) _ m =>
      ∃ a b, obj = .loc a ∧ m.blocks[a.block]? = some (some b) ∧
        (b.phase = .constructing ∨ b.phase = .destroying) ∧ IsRecord b
  | _ => observe s t = []

def Plain (s : State) := ∀ t, observe s t = [] → Quiet s t

theorem Quiet.empty {s t : State} (h : Quiet s t) : observe s t = [] := by
  cases s with
  | final => rfl
  | live k vs m =>
    cases k with
    | nil => rfl
    | cons cmd _ => cases cmd <;> first | rfl | contradiction

/-- An actual adoption moves the registration off the receiver scope,
installing its name on a live block owned by a constructing parent. -/
def Transfer (m : Memory) (x : Debt) (t : State) : Prop :=
  ∃ a : Addr, ∃ parent child scope ss k vs out remaining,
    m.blocks[a.block]? = some (some parent) ∧ parent.phase = .constructing ∧
    m.blocks[x.addr.block]? = some (some child) ∧ child.phase = .live ∧
    child.destructor = none ∧ x.block = {child with destructor := some x.dtor} ∧
    (∃ f ∈ parent.fields, f.binding = some x.addr ∧ f.isRef = false ∧
      child.position = some (a.block, f.offset)) ∧
    m.scopes = scope :: ss ∧ scope.exits = [(x.dtor, .loc x.addr)] ∧
    t = .live k vs out ∧ out.scopes = remaining :: ss ∧ remaining.exits = [] ∧
    out.blocks[x.addr.block]? = some (some x.block)

end Theseus.Lifetime
