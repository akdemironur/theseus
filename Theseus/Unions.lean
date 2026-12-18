import Theseus.Control

namespace Theseus

/-- One storage allocation for all overlapping fields. The frontend
    restricts the designator to a direct member of a named local. -/
structure UnionSlot where
  addr : Addr
  block : Block
  data : UnionData

private def unionAddr (m : Memory) : UnionTarget → Checked Addr
  | .initial a _ => .ok a
  | .named id => do
    let .loc a ← m.lookup id | throw (.unsupported "expected a union object")
    pure a

private def unionData (a : Addr) (b : Block) (target : UnionTarget)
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
  match unionAddr m target with
  | .error f => .error f
  | .ok a =>
    match m.blocks[a.block]? with
    | some (some b) =>
      match unionData a b target field with
      | .ok u => .ok ⟨a, b, u⟩
      | .error f => .error f
    | _ => .error (.ub "object outside its lifetime")

def UnionSlot.publish (s : UnionSlot) (m : Memory) (u : UnionData) : Memory :=
  let b := {s.block with phase := .live, variants := some u}
  {m with blocks := m.blocks.setIfInBounds s.addr.block (some b)}

/-- Publishing a variant leaves the owner identity, storage class, names,
    cleanup obligations and every other block unchanged. -/
theorem UnionSlot.publish_spec (s : UnionSlot) (m : Memory) (u : UnionData)
    (h : m.blocks[s.addr.block]? = some (some s.block)) :
    let out := s.publish m u
    Memory.SlotFrame m out s.addr ∧
      out.blocks[s.addr.block]? = some (some {s.block with phase := .live, variants := some u}) := by
  have bound := (Array.getElem?_eq_some_iff.mp h).choose
  exact ⟨⟨rfl, by simp [publish], fun j hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)⟩,
    by simp [publish, bound]⟩

theorem Memory.unionSlot_block {m : Memory} {s : UnionSlot}
    (h : m.unionSlot target field = .ok s) :
    m.blocks[s.addr.block]? = some (some s.block) := by
  unfold unionSlot at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  assumption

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

def loadUnion (i : Info) (owner field : String) (k : Code) (vs : Stack) (m : Memory) : State :=
  match m.unionSlot (.named owner) (some field) with
  | .error f => checked i (.error f)
  | .ok s =>
    match s.data.read field with
    | some n => .live k (.num n :: vs) m
    | none => checked i (.error (.ub "read of inactive union member"))

theorem unionLoad_iff :
    UnionLoad i owner field k vs m t ↔ loadUnion i owner field k vs m = t := by
  constructor
  · intro h
    cases h with
    | fault he => simp [loadUnion, he]
    | live he hr | inactive he hr => simp [loadUnion, he, UnionData.read_iff.mp hr]
  · rintro rfl
    cases he : m.unionSlot (.named owner) (some field) with
    | error => simp only [loadUnion, he]; exact .fault he
    | ok s =>
      cases hr : s.data.read field <;> simp only [loadUnion, he, hr]
      · exact .inactive he (UnionData.read_iff.mpr hr)
      · exact .live he (UnionData.read_iff.mpr hr)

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

def commitUnion (i : Info) (target : UnionTarget) (k : Code) (m : Memory)
    (field : Option String) (vs : Stack) : State :=
  match m.unionSlot target field with
  | .error f => checked i (.error f)
  | .ok s =>
    match field, vs with
    | none, _ => .live k vs (s.publish m s.data)
    | some id, .num n :: rest => .live k rest (s.publish m (s.data.store id n))
    | _, _ => checked i (.error (.unsupported "expected an integer union member value"))

theorem unionCommit_iff :
    UnionCommit i target k m field vs t ↔ commitUnion i target k m field vs = t := by
  constructor
  · intro h
    cases h with
    | fault he | empty he => simp [commitUnion, he]
    | store he hs => simp [commitUnion, he, UnionData.store_iff.mp hs]
    | @invalid _ _ vs he no =>
      rcases vs with _ | ⟨v, rest⟩
      · simp [commitUnion, he]
      · cases v <;> first | exact (no _ _ rfl).elim | simp [commitUnion, he]
  · rintro rfl
    cases he : m.unionSlot target field with
    | error => simp only [commitUnion, he]; exact .fault he
    | ok s =>
      simp only [commitUnion, he]
      split
      · exact .empty he
      · exact .store he (UnionData.store_iff.mpr rfl)
      · cases field
        · contradiction
        · exact .invalid he (by intros; apply_assumption; rfl)

/-- A successful member store couples the lifetime transition to the
    actual block update. The owner's own generation does not change. -/
theorem commitUnion_spec {m : Memory} {s : UnionSlot}
    (found : m.unionSlot target (some field) = .ok s) (i : Info) (k : Code) (vs : Stack) (n : Int) :
    ∃ out u, UnionCommit i target k m (some field) (.num n :: vs) (.live k vs out) ∧
      Memory.SlotFrame m out s.addr ∧
      out.blocks[s.addr.block]? = some (some {s.block with phase := .live, variants := some u}) ∧
      s.data.Store field n u ∧ u.read field = some n ∧
      ∀ other, other ≠ field → u.read other = none := by
  let u := s.data.store field n
  have change : s.data.Store field n u := UnionData.store_iff.mpr rfl
  obtain ⟨frame, block⟩ := s.publish_spec m u (Memory.unionSlot_block found)
  exact ⟨s.publish m u, u, .store found change, frame, block, change,
    UnionData.read_store .., fun _ ne => UnionData.read_other _ _ ne.symm⟩

/-- A successful default initialization starts the owner with no active
    member. No phantom zero from an earlier lifetime can be observed. -/
theorem defaultUnion_empty {m : Memory} {s : UnionSlot}
    (found : m.unionSlot (.initial a fields) none = .ok s) :
    s.data.active = none ∧ s.data.generation = 0 := by
  simp only [Memory.unionSlot, unionAddr] at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  rename_i he
  cases found
  simp [unionData, Bind.bind, Except.bind] at he
  split at he <;> try contradiction
  split at he <;> try contradiction
  split at he <;> cases he
  exact ⟨rfl, rfl⟩

/-- A throwing operand discards the pending store. Temporaries created
    during evaluation survive through the store, then leave scope. -/
inductive UnionPlan (i : Info) (target : UnionTarget) (k : Code) (vs : Stack) (m : Memory) :
    Option (String × Expr) → State → Prop where
  | default : UnionPlan i target k vs m none (.live (.commitUnion i target none :: k) vs m)
  | plain : (∀ j x, e ≠ .cleanup j x) → UnionPlan i target k vs m (some (field, e))
      (.live (.eval e :: .commitUnion i target (some field) :: k) vs m)
  | cleanup : UnionPlan i target k vs m (some (field, .cleanup j e))
      (.live (.eval e :: .commitUnion i target (some field) :: .leave :: k) vs m.enter)

def planUnion (i : Info) (target : UnionTarget) (k : Code) (vs : Stack) (m : Memory) :
    Option (String × Expr) → State
  | none => .live (.commitUnion i target none :: k) vs m
  | some (field, .cleanup _ e) =>
    .live (.eval e :: .commitUnion i target (some field) :: .leave :: k) vs m.enter
  | some (field, e) => .live (.eval e :: .commitUnion i target (some field) :: k) vs m

theorem unionPlan_iff : UnionPlan i target k vs m init t ↔ planUnion i target k vs m init = t := by
  constructor
  · intro h
    cases h with
    | default | cleanup => rfl
    | @plain e _ no => cases e <;> first | rfl | exact (no _ _ rfl).elim
  · rintro rfl
    rcases init with _ | ⟨field, e⟩
    · exact .default
    · cases e <;> first | exact .cleanup | exact .plain (by simp)

inductive UnionDeclaration (i : Info) (x : Param) (fields : List Param)
    (init : Option (String × Expr)) (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | fault : m.reserveLocal x = .error f →
      UnionDeclaration i x fields init k vs m (checked i (.error f))
  | reserved : m.reserveLocal x = .ok (m', a) →
      UnionPlan i (.initial a fields) k vs m' init t → UnionDeclaration i x fields init k vs m t

def declareUnion (i : Info) (x : Param) (fields : List Param) (init : Option (String × Expr))
    (k : Code) (vs : Stack) (m : Memory) : State :=
  match m.reserveLocal x with
  | .error f => checked i (.error f)
  | .ok (m', a) => planUnion i (.initial a fields) k vs m' init

theorem unionDeclaration_iff : UnionDeclaration i x fields init k vs m t ↔
    declareUnion i x fields init k vs m = t := by
  constructor
  · intro h
    cases h with
    | fault he => simp [declareUnion, he]
    | reserved he hp => simp [declareUnion, he, unionPlan_iff.mp hp]
  · rintro rfl
    rcases he : m.reserveLocal x with f | ⟨m', a⟩ <;> simp only [declareUnion, he]
    · exact .fault he
    · exact .reserved he (unionPlan_iff.mpr rfl)

end Theseus
