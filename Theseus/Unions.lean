import Theseus.Control

namespace Theseus.UnionData

/-- The caller checks the field declaration and the owner's lifetime.
    Two members of the same type can still have different identities. -/
inductive Read (u : UnionData) (field : String) : Option Int → Prop where
  | live : u.active = some (field, n) → Read u field (some n)
  | empty : u.active = none → Read u field none
  | other : u.active = some (previous, n) → previous ≠ field → Read u field none

/-- A switch implicitly creates a fresh member before the scalar store.
    The two actions have no observable intermediate point in this fragment. -/
inductive Store (u : UnionData) (field : String) (n : Int) : UnionData → Prop where
  | first : u.active = none →
      Store u field n {u with generation := u.generation + 1, active := some (field, n)}
  | write : u.active = some (field, old) →
      Store u field n {u with active := some (field, n)}
  | switch : u.active = some (previous, old) → previous ≠ field →
      Store u field n {u with generation := u.generation + 1, active := some (field, n)}

end Theseus.UnionData

namespace Theseus

/-- One storage allocation for all overlapping fields. The frontend
    restricts the designator to a direct member of a named local. -/
structure UnionSlot where
  addr : Addr
  block : Block
  data : UnionData

protected def unionAddr (m : Memory) : UnionTarget → Checked Addr
  | .initial a _ => .ok a
  | .named id => do
    let .loc a ← m.lookup id | throw (.unsupported "expected a union object")
    pure a

protected def unionData (a : Addr) (b : Block) (target : UnionTarget)
    (field : Option String) : Checked UnionData := do
  unless a.block != 0 && a.index == 0 && b.storage == .auto && b.size == 1 do
    throw (.unsupported "invalid union destination")
  let some (.record _) := b.ty | throw (.unsupported "expected a union type")
  let data ← match target with
    | .initial _ fields => do
      unless b.phase == .reserved && b.variants.isNone do
        throw (.unsupported "invalid union initialization")
      pure {fields : UnionData}
    | .named _ => do
      unless b.phase == .live do throw (.ub "object outside its lifetime")
      let some u := b.variants | throw (.unsupported "expected a union object")
      unless field.isSome do throw (.unsupported "missing union member")
      pure u
  if let some id := field then
    unless data.fields.any (fun f => f.id == id) do throw (.unsupported "unknown union member")
  return data

/-- A declaration owns a fresh reserved slot. An assignment or load must
    find an already live owner, even when it has no active member yet. -/
def Memory.unionSlot (m : Memory) (target : UnionTarget) (field : Option String) :
    Checked UnionSlot :=
  match Theseus.unionAddr m target with
  | .error f => .error f
  | .ok a =>
    match m.blocks[a.block]? with
    | some (some b) =>
      match Theseus.unionData a b target field with
      | .ok u => .ok ⟨a, b, u⟩
      | .error f => .error f
    | _ => .error (.ub "object outside its lifetime")

def UnionSlot.publish (s : UnionSlot) (m : Memory) (u : UnionData) : Memory :=
  let b := {s.block with phase := .live, variants := some u}
  {m with blocks := m.blocks.setIfInBounds s.addr.block (some b)}

/-- [basic.life]/7. Converting a variant glvalue to an integer requires
    the exact live field, even if another field has the same type. -/
inductive UnionLoad (i : Info) (owner field : String) (k : Code) (vs : Stack) (m : Memory) :
    State → Prop where
  | fault : m.unionSlot (.named owner) (some field) = .error f →
      UnionLoad i owner field k vs m (checked i (.error f))
  | live {s : UnionSlot} : m.unionSlot (.named owner) (some field) = .ok s →
      s.data.Read field (some n) → UnionLoad i owner field k vs m (.live k (.num n :: vs) m)
  | inactive {s : UnionSlot} : m.unionSlot (.named owner) (some field) = .ok s →
      s.data.Read field none → UnionLoad i owner field k vs m
        (checked i (.error (.ub "read of inactive union member")))

/-- [class.union]/6. Only the direct assignment continuation may replace
    an active variant. An absent field denotes default initialization. -/
inductive UnionCommit (i : Info) (target : UnionTarget) (k : Code) (m : Memory) :
    Option String → Stack → State → Prop where
  | fault : m.unionSlot target field = .error f →
      UnionCommit i target k m field vs (checked i (.error f))
  | empty {s : UnionSlot} : m.unionSlot target none = .ok s →
      UnionCommit i target k m none vs (.live k vs (s.publish m s.data))
  | store {s : UnionSlot} : m.unionSlot target (some field) = .ok s →
      s.data.Store field n u → UnionCommit i target k m (some field) (.num n :: vs)
        (.live k vs (s.publish m u))
  | invalid : m.unionSlot target (some field) = .ok s →
      (∀ n rest, vs ≠ .num n :: rest) → UnionCommit i target k m (some field) vs
        (checked i (.error (.unsupported "expected an integer union member value")))

/-- A throwing operand discards the pending store. Temporaries created
    during evaluation survive through the store, then leave scope. -/
inductive UnionPlan (i : Info) (target : UnionTarget) (k : Code) (vs : Stack) (m : Memory) :
    Option (String × Expr) → State → Prop where
  | default : UnionPlan i target k vs m none (.live (.commitUnion i target none :: k) vs m)
  | plain : (∀ j x, e ≠ .cleanup j x) → UnionPlan i target k vs m (some (field, e))
      (.live (.eval e :: .commitUnion i target (some field) :: k) vs m)
  | cleanup : UnionPlan i target k vs m (some (field, .cleanup j e))
      (.live (.eval e :: .commitUnion i target (some field) :: .leave :: k) vs m.enter)

inductive UnionDeclaration (i : Info) (x : Param) (fields : List Param)
    (init : Option (String × Expr)) (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | fault : m.reserveLocal x = .error f →
      UnionDeclaration i x fields init k vs m (checked i (.error f))
  | reserved : m.reserveLocal x = .ok (m', a) →
      UnionPlan i (.initial a fields) k vs m' init t → UnionDeclaration i x fields init k vs m t

end Theseus
