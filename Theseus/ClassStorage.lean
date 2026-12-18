import Theseus.Memory

namespace Theseus

/-- A placement continuation retains the complete storage coordinate,
    the original declaration and its implicit destructor obligation. -/
structure ClassKey where
  addr : Addr
  id : String
  name : String
  dtor : String
  deriving Repr, Inhabited, DecidableEq

namespace Memory

/-- Follow only ordinary non-overlapping member bindings. References to
    scalars never confer ownership, even when they refer into this tree. -/
def ordinaryChild (m : Memory) (a : Addr) (f : Member) (t : Param) :
    Option (Addr × Block) := do
  let x ← f.binding
  let some c ← m.blocks[x.block]? | none
  guard (x.index == 0 && a.block < x.block && decide (c.storage = .member) &&
    c.position == some (a.block, f.offset) && c.size == 1 && decide (c.ty = some t.ty) &&
    c.localDecl.isNone && c.scalarPrefix.isNone && c.elements.isNone &&
    c.arraySite.isNone && c.rowSite.isNone && c.pending.isNone && c.whole.isNone &&
    c.derivedRoot.isNone && c.variants.isNone)
  return (x, c)

/-- Only ordinary non-overlapping scalar members own storage here. A
    reference member may be rebound but its referent is never reset. -/
def flatFields (m : Memory) (a : Addr) (b : Block) (r : Record) : Bool :=
  r.virtuals.isEmpty && !r.virtualDtor && b.fields.length == r.fields.length &&
    (b.fields.zip r.fields).all fun (f, p) =>
      f.id == p.id && f.isRef == p.isRef && scalarElement p.ty &&
      (f.isRef || match f.binding with
        | none => false
        | some x => x.index == 0 && x.block != 0 && x.block != a.block &&
          m.blocks[x.block]?.join.any fun c =>
            c.storage == .member && c.position == some (a.block, f.offset) &&
            c.size == 1 && c.ty == some p.ty && c.scalarPrefix.isNone &&
            c.elements.isNone && c.arraySite.isNone && c.destructor.isNone)

/-- Keeping the original registration in its original position matters
    when a later local has already completed, or a handler performs a retry. -/
def scheduled (m : Memory) (a : Addr) (d : String) : Bool :=
  m.scopes.any fun s => s.owned.contains a.block &&
    s.exits.any fun (fn, obj) => fn == d && obj == .loc a

/-- Declaration identity and lexical responsibility are independent
    of the shape of a complete object or its current lifetime phase. -/
inductive ClassOwner (p : Program) (m : Memory) (id name : String) : ClassKey → Block → Record → Prop where
  | localSlot {a b r} : m.lookup id = .ok (.loc a) →
      m.blocks[a.block]? = some (some b) → p.records.find? (·.name == name) = some r →
      m.inConstant = false → a.block ≠ 0 → a.index = 0 → b.storage = .auto →
      b.localDecl = some id → b.ty = some (.record name) → b.size = 1 →
      b.elements = none → b.position = none → b.arraySite = none → b.scalarPrefix = none →
      m.scheduled a (r.dtor.getD "") = true →
      ClassOwner p m id name ⟨a, id, name, r.dtor.getD ""⟩ b r

def classOwner? (m : Memory) (p : Program) (id name : String) : Option (ClassKey × Block × Record) := do
  let .ok (.loc a) := m.lookup id | none
  let some b ← m.blocks[a.block]? | none
  let r ← p.records.find? (·.name == name)
  if m.inConstant = false ∧ a.block ≠ 0 ∧ a.index = 0 ∧ b.storage = .auto ∧
      b.localDecl = some id ∧ b.ty = some (.record name) ∧ b.size = 1 ∧
      b.elements.isNone = true ∧ b.position = none ∧ b.arraySite = none ∧ b.scalarPrefix = none ∧
      m.scheduled a (r.dtor.getD "") then
    some (⟨a, id, name, r.dtor.getD ""⟩, b, r)
  else none

theorem classOwner_iff {id name : String} :
    ClassOwner p m id name key b r ↔ m.classOwner? p id name = some (key, b, r) := by
  constructor
  · intro h
    cases h with
    | localSlot hx hb hr rt nz ix kind own ty len elems pos arr pref due =>
      simp [classOwner?, hx, hb, hr, rt, nz, ix, kind, own, ty, len, elems, pos, arr, pref, due]
  · intro h
    unfold classOwner? at h
    split at h <;> try contradiction
    rename_i a hx
    rcases hb : m.blocks[a.block]? with _ | (_ | b) <;> simp [hb] at h
    cases hr : p.records.find? (·.name == name) with
    | none => simp [hr] at h
    | some r =>
      simp [hr] at h
      obtain ⟨⟨rt, nz, ix, kind, own, ty, len, elems, pos, arr, pref, due⟩, rfl, rfl, rfl⟩ := h
      exact .localSlot hx hb hr rt nz ix kind own ty len elems pos arr pref due

inductive ClassSlot (p : Program) (m : Memory) (id name : String) : ClassKey → Prop where
  | localSlot {a b r} : m.lookup id = .ok (.loc a) →
      m.blocks[a.block]? = some (some b) → p.records.find? (·.name == name) = some r →
      m.inConstant = false → a.block ≠ 0 → a.index = 0 → b.storage = .auto →
      b.localDecl = some id → b.ty = some (.record name) → b.size = 1 →
      b.elements = none → b.position = none → b.arraySite = none → b.scalarPrefix = none →
      m.flatFields a b r = true → m.scheduled a (r.dtor.getD "") = true →
      ClassSlot p m id name ⟨a, id, name, r.dtor.getD ""⟩

def classSlot? (m : Memory) (p : Program) (id name : String) : Option ClassKey := do
  let (key, b, r) ← m.classOwner? p id name
  if m.flatFields key.addr b r then some key else none

theorem classSlot_iff {id name : String} :
    ClassSlot p m id name key ↔ m.classSlot? p id name = some key := by
  constructor
  · intro h
    cases h with
    | @localSlot a b r hx hb hr rt nz ix kind own ty len elems pos arr pref flat due =>
      have owner : ClassOwner p m id name ⟨a, id, name, r.dtor.getD ""⟩ b r :=
        .localSlot hx hb hr rt nz ix kind own ty len elems pos arr pref due
      simp [classSlot?, classOwner_iff.mp owner, flat]
  · intro h
    unfold classSlot? at h
    rcases he : m.classOwner? p id name with _ | ⟨key', b, r⟩ <;> simp [he] at h
    obtain ⟨flat, rfl⟩ := h
    cases classOwner_iff.mpr he with
    | localSlot hx hb hr rt nz ix kind own ty len elems pos arr pref due =>
      exact .localSlot hx hb hr rt nz ix kind own ty len elems pos arr pref flat due

inductive ClassAction where
  | reserve
  | start (zeroed : Bool)
  | publish
  | retire (source : String)
  deriving Repr, DecidableEq

/-- [basic.life]/1,5,8–9, [except.ctor]/2. Only successful completion
    reaches live. Failure can precede the constructor or interrupt it. -/
inductive AllowedClassAction : Phase → ClassAction → Prop where
  | replace : AllowedClassAction .live .reserve
  | retry : AllowedClassAction .ended .reserve
  | beginCtor : AllowedClassAction .reserved (.start z)
  | complete : AllowedClassAction .constructing .publish
  | argumentFailure : AllowedClassAction .reserved (.retire loc)
  | ctorFailure : AllowedClassAction .constructing (.retire loc)
  | destroyed : AllowedClassAction .destroying (.retire loc)

def classAllowed : Phase → ClassAction → Bool
  | .live, .reserve | .ended, .reserve | .reserved, .start _
  | .constructing, .publish | .reserved, .retire _ | .constructing, .retire _
  | .destroying, .retire _ => true
  | _, _ => false

theorem classAllowed_iff : AllowedClassAction phase op ↔ classAllowed phase op = true := by
  constructor
  · intro h; cases h <;> rfl
  · cases phase <;> cases op <;> intro h <;> first | contradiction | constructor

def ownsField (b : Block) (j : Nat) : Bool :=
  b.fields.any fun f => !f.isRef && f.binding.any (·.block == j)

def classRoot (key : ClassKey) (b : Block) : ClassAction → Block
  | .reserve => { b with
      phase := .reserved, generation := b.generation + 1,
      owedAt := none, zeroed := false, fields := b.fields.map fun f =>
        if f.isRef then {f with binding := none} else f }
  | .start z => { b with phase := .constructing, zeroed := z }
  | .publish => { b with phase := .live }
  | .retire loc => { b with
      phase := .ended,
      owedAt := if key.dtor.isEmpty then none else some loc }

def classField (op : ClassAction) (c : Block) : Block :=
  match op with
  | .reserve => {c with
      phase := .reserved, generation := c.generation + 1,
      cells := ∅, fill := .uninit, zeroed := false}
  | .start z => {c with zeroed := z, fill := if z then zero (c.ty.getD .int) else .uninit}
  | .publish => c
  | .retire _ => {c with phase := .ended, cells := ∅, fill := .uninit}

/-- Specify the update pointwise, including unrelated blocks and tombstones.
    No field receives a new coordinate. Aliases into ordinary members thus
    follow transparent replacement under [basic.life]/8. -/
structure ClassImage (m out : Memory) (key : ClassKey) (b : Block) (op : ClassAction) : Prop where
  scopes : out.scopes = m.scopes
  root : out.blocks[key.addr.block]? = some (some (classRoot key b op))
  members : ∀ j, j ≠ key.addr.block → ownsField b j = true →
    out.blocks[j]? = m.blocks[j]?.map (Option.map (classField op))
  other : ∀ j, j ≠ key.addr.block → ownsField b j = false → out.blocks[j]? = m.blocks[j]?

def editClass (m : Memory) (key : ClassKey) (b : Block) (op : ClassAction) : Memory :=
  {m with blocks := m.blocks.mapIdx fun j entry =>
    if j = key.addr.block then some (classRoot key b op)
    else if ownsField b j then entry.map (classField op) else entry}

theorem classImage_iff {m out : Memory} {key : ClassKey}
    (present : m.blocks[key.addr.block]? = some (some b)) :
    ClassImage m out key b op ↔ m.editClass key b op = out := by
  constructor
  · intro h
    have blocks : (m.editClass key b op).blocks = out.blocks := by
      apply Array.ext_getElem?
      intro j
      by_cases root : j = key.addr.block
      · subst j; simp [editClass, present, h.root]
      cases member : ownsField b j with
      | false => simp [editClass, root, member, h.other j root member]
      | true => simp [editClass, root, member, h.members j root member]
    have scopes : (m.editClass key b op).scopes = out.scopes := h.scopes.symm
    generalize m.editClass key b op = mid at *
    cases mid; cases out; congr
  · rintro rfl
    refine ⟨rfl, by simp [editClass, present], ?_, ?_⟩
    · intro j ne member; simp [editClass, ne, member]
    · intro j ne other; simp [editClass, ne, other]

inductive ClassTransition (m : Memory) (key : ClassKey) (op : ClassAction) :
    Except Fault Memory → Prop where
  | change : m.blocks[key.addr.block]? = some (some b) →
      AllowedClassAction b.phase op → ClassImage m out key b op →
      ClassTransition m key op (.ok out)
  | invalid : (∀ b, m.blocks[key.addr.block]? = some (some b) → ¬AllowedClassAction b.phase op) →
      ClassTransition m key op (.error (.unsupported "invalid class lifetime transition"))

def changeClass (m : Memory) (key : ClassKey) (op : ClassAction) : Except Fault Memory :=
  match m.blocks[key.addr.block]? with
  | some (some b) =>
    if classAllowed b.phase op then .ok (m.editClass key b op)
    else .error (.unsupported "invalid class lifetime transition")
  | _ => .error (.unsupported "invalid class lifetime transition")

theorem classTransition_iff :
    ClassTransition m key op result ↔ m.changeClass key op = result := by
  constructor
  · intro h
    cases h with
    | change hb ha hi => simp [changeClass, hb, classAllowed_iff.mp ha, (classImage_iff hb).mp hi]
    | invalid bad =>
      rcases hb : m.blocks[key.addr.block]? with _ | (_ | b) <;> simp [changeClass, hb]
      simpa using mt classAllowed_iff.mpr (bad b hb)
  · rintro rfl
    rcases hb : m.blocks[key.addr.block]? with _ | (_ | b) <;> simp only [changeClass, hb]
    · exact .invalid (by simp [hb])
    · exact .invalid (by simp [hb])
    split
    · exact .change hb (classAllowed_iff.mpr (by assumption)) ((classImage_iff hb).mpr rfl)
    · exact .invalid (by simp [classAllowed_iff, *])

end Memory
end Theseus
