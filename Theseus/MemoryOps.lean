import Theseus.Memory
import Theseus.GuardOrder

/-! Executable storage operations for the interpreter. The C++ model
specifies the corresponding relations independently in Theseus.Memory. -/
namespace Theseus.Memory

/-- Materialization alone transfers no ownership. A failed initialization
    must unwind its already constructed temporaries in their original order. -/
def markExtension (m : Memory) (obj : Value) : Except Fault Memory := do
  let (id, inner, outer, rest) ← m.extensionTarget obj
  return { m with scopes := {inner with extended := id :: inner.extended} :: outer :: rest }

/-- Stable separation by complete object identity. Ownership and actions
    each have their own order, which may differ from reservation order. -/
def moveSelected (m : Memory) (inner outer : Scope) (rest : List Scope)
    (selected : Nat → Bool) : Memory :=
  let (owned, localIds) := inner.owned.partition selected
  let (moves, stays) := inner.exits.partition (selectedCleanup selected)
  let inner' := {inner with owned := localIds, exits := stays, extended := []}
  let outer' := {outer with owned := owned ++ outer.owned, exits := moves ++ outer.exits}
  {m with scopes := inner' :: outer' :: rest}

/-- A named object always brings its own result storage. -/
def promote (m : Memory) (obj : Value) : Except Fault Memory := do
  let (id, inner, outer, rest) ← m.extensionTarget obj
  return m.moveSelected inner outer rest (movesWith inner id)

/-- A reference can select an existing object or even a call result.
    Only executed qualifying materializations move, never the borrowed
    address just because it happens to be the value of the initializer. -/
def commitMarked (m : Memory) : Except Fault Memory :=
  match m.scopes with
  | inner :: outer :: rest =>
    .ok (m.moveSelected inner outer rest inner.extended.contains)
  | _ => .error (.unsupported "no enclosing scope")

/-- On failure, a completed element still needs its extended referents
    throughout destruction. Leave ordinary temporaries ahead of the array
    and older objects in place. No scope acquires any new cleanup. -/
def orderRollback (m : Memory) (root : Option Nat) : Memory :=
  match root, m.scopes with
  | some id, s :: rest =>
    let owned := orderGuard (· == id) s.extended.contains s.owned
    let exits := orderGuard (selectedCleanup (· == id))
      (selectedCleanup s.extended.contains) s.exits
    { m with scopes := {s with owned, exits} :: rest }
  | _, _ => m

def attachElement (m : Memory) (arr element : Value) : Except Fault Memory := do
  let out ← m.recordElement arr element
  return out.orderRollback (out.rollbackTarget arr)

/-- [basic.life]/6–7, [basic.stc.inherit]/1. A finished subobject
    retains its storage, location and bounds during sibling teardown.
    Revoke the entire initialized prefix and the destructor obligation.
    A complete object releases its storage at the end of cleanup. -/
def finishDestruction (m : Memory) (obj : Value) : Memory :=
  match obj with
  | .loc a =>
    match m.blocks[a.block]? with
    | some (some b) =>
      if b.storage = .member then
        let ended := {b with phase := .ended, scalarPrefix := none, destructor := none}
        {m with blocks := m.blocks.setIfInBounds a.block (some ended)}
      else m.endRecord obj
    | _ => m.endRecord obj
  | _ => m.endRecord obj

/-- Matching the back-link prevents a first data member at offset zero
    from being mistaken for the result of taking the array's address. -/
def completeExtent (m : Memory) (id : Nat) : Option (Nat × Nat) := do
  let some b ← m.blocks[id]? | none
  match b.position with
  | none => if 0 < b.size then some (id, b.size) else none
  | some (root, offset) =>
    let some owner ← m.blocks[root]? | none
    if offset = 0 ∧ b.size = 1 ∧ owner.whole = some ⟨id, 0⟩ ∧
        owner.position = none ∧ 0 < owner.size then some (root, 1)
    else none

def unspecifiedEq (m : Memory) (a b : Addr) : Bool :=
  match m.completeExtent a.block, m.completeExtent b.block with
  | some (x, n), some (y, k) =>
    x != y && ((a.index == 0 && b.index == k) || (b.index == 0 && a.index == n))
  | _, _ => false

end Theseus.Memory
