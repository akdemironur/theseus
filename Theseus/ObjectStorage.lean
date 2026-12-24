import Theseus.Memory

/-! Storage identity, selection and lifetime changes for scalars and class objects. -/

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

/-- [expr.type]/1, [dcl.init.ref] and [basic.life]/5–8. A reference selects
    a storage coordinate. Its declaration and the owning
    declaration must still designate that very same coordinate. No
    lvalue-to-rvalue conversion is required, even in the lifetime gap. -/
inductive LocalTarget (m : Memory) (name : String) : String → Prop where
  | named {a b} : m.lookup name = .ok (.loc a) → m.blocks[a.block]? = some (some b) →
      b.localDecl = some owner → m.lookup owner = .ok (.loc a) → LocalTarget m name owner

/-- The frontend checks the original qualification and selected allocation
    function. The store independently checks the declaration identity,
    complete extent and storage kind. Even int[1] lacks this authority. -/
structure IntSlot (m : Memory) (id : String) (a : Addr) (b : Block) : Prop where
  runtime : m.inConstant = false
  name : m.lookup id = .ok (.loc a)
  nonnull : a.block ≠ 0
  start : a.index = 0
  block : m.blocks[a.block]? = some (some b)
  owner : b.localDecl = some id
  kind : b.storage = .auto
  whole : b.position = none
  scalar : b.scalarPrefix = none
  direct : b.arraySite = none
  size : b.size = 1
  type : b.ty = some .int

inductive ScalarAction where
  | destroy | reuse
  deriving Repr, DecidableEq

/-- N4861 [expr.prim.id.dtor]/2, [basic.life]/1,5,8. Destruction retains
    the slot. Reuse of either a live or an explicitly ended slot reserves
    a distinct object. Only the ensuing Initialization starts its lifetime. -/
inductive ScalarTransition (m : Memory) (id : String) :
    ScalarAction → Except Fault (Memory × Addr) → Prop where
  | destroy {a b} : IntSlot m id a b → b.phase = .live →
      ScalarTransition m id .destroy (.ok ({m with
        blocks := m.blocks.setIfInBounds a.block
          (some {b with phase := .ended, cells := ∅, fill := .uninit})}, a))
  | reuse {a b} : IntSlot m id a b → (b.phase = .live ∨ b.phase = .ended) →
      ScalarTransition m id .reuse (.ok ({m with
        blocks := m.blocks.setIfInBounds a.block
          (some {b with phase := .reserved, generation := b.generation + 1,
                          cells := ∅, fill := .uninit})}, a))
  | absent : (∀ a b, ¬IntSlot m id a b) →
      ScalarTransition m id action (.error (.unsupported "expected a complete automatic int"))
  | inactive {a b} : IntSlot m id a b → b.phase ≠ .live →
      (action = .reuse → b.phase ≠ .ended) →
      ScalarTransition m id action (.error (.unsupported "invalid scalar lifetime transition"))

/-- [expr.new]/25, [new.delete.placement]/7–9, CWG 2721. Reuse preceded
    the throwing initializer. The old object cannot revive and the new
    one never became live. Matching placement delete retains the storage. -/
inductive CancelPlacement (m : Memory) (id : String) (a : Addr) : Except Fault Memory → Prop where
  | cancel {b} : IntSlot m id a b → b.phase = .reserved →
      CancelPlacement m id a (.ok {m with
        blocks := m.blocks.setIfInBounds a.block
          (some {b with phase := .ended, cells := ∅, fill := .uninit})})
  | absent : (∀ b, ¬IntSlot m id a b) →
      CancelPlacement m id a (.error (.unsupported "invalid placement destination"))
  | inactive {b} : IntSlot m id a b → b.phase ≠ .reserved →
      CancelPlacement m id a (.error (.unsupported "placement destination is not reserved"))

/-- Owner resolution is shared with classes. The scalar transition
    separately checks that the complete destination is an integer. -/
abbrev ScalarTarget := LocalTarget

/-- Preserve the owner ID for pending commits and exceptional cleanup.
    Only the owner has authority to operate on the complete int slot. -/
inductive SelectedTransition (m : Memory) (name : String) (action : ScalarAction) :
    Except Fault (String × Memory × Addr) → Prop where
  | change : ScalarTarget m name owner → ScalarTransition m owner action (.ok (out, a)) →
      SelectedTransition m name action (.ok (owner, out, a))
  | failure : ScalarTarget m name owner → ScalarTransition m owner action (.error f) →
      SelectedTransition m name action (.error f)
  | absent : (∀ owner, ¬ScalarTarget m name owner) →
      SelectedTransition m name action (.error (.unsupported "expected a complete automatic int"))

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

inductive ClassSlot (p : Program) (m : Memory) (id name : String) : ClassKey → Prop where
  | localSlot {a b r} : m.lookup id = .ok (.loc a) →
      m.blocks[a.block]? = some (some b) → p.records.find? (·.name == name) = some r →
      m.inConstant = false → a.block ≠ 0 → a.index = 0 → b.storage = .auto →
      b.localDecl = some id → b.ty = some (.record name) → b.size = 1 →
      b.elements = none → b.position = none → b.arraySite = none → b.scalarPrefix = none →
      m.flatFields a b r = true → m.scheduled a (r.dtor.getD "") = true →
      ClassSlot p m id name ⟨a, id, name, r.dtor.getD ""⟩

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

/-- [expr.type]/1, [dcl.init.ref]/2, [basic.life]/6–8. A class lvalue
    can use exactly the complete object to which it is bound. The slot
    still belongs to the original automatic declaration. -/
inductive ClassTarget (p : Program) (m : Memory) (id name : String) : ClassKey → Prop where
  | bound : m.lookup id = .ok (.loc key.addr) → ClassSlot p m key.id name key →
      ClassTarget p m id name key

/-- The physical child relation is independent of the lifetime phase.
    In particular a failed constructor does not sever these links. -/
structure ChildSlot (m : Memory) (a : Addr) (f : Member) (t : Param) (x : Addr) (c : Block) : Prop where
  binding : f.binding = some x
  present : m.blocks[x.block]? = some (some c)
  start : x.index = 0
  later : a.block < x.block
  storage : c.storage = .member
  position : c.position = some (a.block, f.offset)
  size : c.size = 1
  ty : c.ty = some t.ty
  localDecl : c.localDecl = none
  scalarPrefix : c.scalarPrefix = none
  elements : c.elements = none
  arraySite : c.arraySite = none
  rowSite : c.rowSite = none
  pending : c.pending = none
  whole : c.whole = none
  derivedRoot : c.derivedRoot = none
  variants : c.variants = none

structure OrdinaryMember (f : Member) (t : Param) : Prop where
  same : f.id = t.id
  ref : f.isRef = t.isRef
  noBase : t.id.startsWith "base:" = false
  noVirtual : t.id.startsWith "virtual:" = false

/-- One declaration contributes either no storage, one scalar, or the
    root of a class member followed by its own ordered descendants. -/
inductive MemberShape (m : Memory) (p : Program) (a : Addr)
    (sub : Addr → Block → Record → List Nat → Prop) (f : Member) (t : Param) :
    List Nat → Prop where
  | reference : OrdinaryMember f t → f.isRef = true → scalarElement t.ty = true →
      MemberShape m p a sub f t []
  | scalar : OrdinaryMember f t → f.isRef = false → ChildSlot m a f t x c →
      scalarElement t.ty = true → c.destructor = none → c.fields = [] →
      MemberShape m p a sub f t [x.block]
  | record : OrdinaryMember f t → f.isRef = false → ChildSlot m a f t x c →
      t.ty = .record name → p.records.find? (·.name == name) = some r →
      (c.destructor = none ∨ c.destructor = some (r.dtor.getD "")) → sub x c r ids →
      MemberShape m p a sub f t (x.block :: ids)

inductive MembersShape (m : Memory) (p : Program) (a : Addr)
    (sub : Addr → Block → Record → List Nat → Prop) :
    List Member → List Param → List Nat → Prop where
  | nil : MembersShape m p a sub [] [] []
  | cons : MemberShape m p a sub f t first → MembersShape m p a sub fs ts rest →
      MembersShape m p a sub (f :: fs) (t :: ts) (first ++ rest)

/-- The bound limits by-value nesting depth, independently of the
    number of siblings. Each record must have exactly the declared fields. -/
def RecordShape (m : Memory) (p : Program) : Nat → Addr → Block → Record → List Nat → Prop
  | 0, _, _, _, _ => False
  | n + 1, a, b, r, ids =>
    r.virtuals = [] ∧ r.virtualDtor = false ∧ b.variants = none ∧ b.derivedRoot = none ∧
      MembersShape m p a (RecordShape m p n) b.fields r.fields ids

inductive NestedFields (m : Memory) (p : Program) (a : Addr) (b : Block) (r : Record) :
    List Nat → Prop where
  | checked : (∃ t ∈ r.fields, t.isRef = false ∧ ∃ name, t.ty = .record name) →
      RecordShape m p (p.records.length + 1) a b r ids → ids.Nodup → NestedFields m p a b r ids

/-- A complete automatic declaration together with its entire owned
    member tree. A reference binding is not an ownership edge. -/
inductive NestedSlot (p : Program) (m : Memory) (id name : String) : ClassKey → List Nat → Prop where
  | owned : ClassOwner p m id name key b r → NestedFields m p key.addr b r ids →
      NestedSlot p m id name key ids

inductive NestedTarget (p : Program) (m : Memory) (id name : String) : ClassKey → Prop where
  | bound : LocalTarget m id owner → NestedSlot p m owner name key ids →
      NestedTarget p m id name key

/-- [basic.life]/8. Reserving a complete replacement changes the
    identities of all corresponding ordinary subobjects. No old child
    destructor remains pending. Reference bindings do not own storage. -/
def treeField (op : ClassAction) (parent : Block) (j : Nat) (c : Block) : Block :=
  match op with
  | .reserve => {classField .reserve c with
      destructor := none
      fields := c.fields.map fun f => if f.isRef then {f with binding := none} else f}
  | .retire loc => {classField (.retire loc) c with destructor := none}
  | .start z => if ownsField parent j then classField (.start z) c else c
  | .publish => c

/-- Pointwise specification over the old store. In particular a kept
    pointer to an ordinary grandchild keeps exactly the same coordinate. -/
structure TreeImage (m out : Memory) (key : ClassKey) (ids : List Nat) (b : Block)
    (op : ClassAction) : Prop where
  scopes : out.scopes = m.scopes
  root : out.blocks[key.addr.block]? = some (some (classRoot key b op))
  child : ∀ j, j ≠ key.addr.block → j ∈ ids →
    out.blocks[j]? = m.blocks[j]?.map (Option.map (treeField op b j))
  other : ∀ j, j ≠ key.addr.block → j ∉ ids → out.blocks[j]? = m.blocks[j]?

/-- A completed child has transferred its destructor to its parent.
    Even the trivial case has a marker (the empty string). Publication
    requires every owned slot to have completed, at every depth. -/
def readyMember (c : Block) : Bool :=
  c.phase == .live && match c.ty with
  | some (.record _) => c.destructor.isSome
  | _ => true

def TreeReady (m : Memory) (ids : List Nat) (op : ClassAction) : Prop :=
  op = .publish → ∀ j ∈ ids, ∃ c, m.blocks[j]? = some (some c) ∧ readyMember c = true

inductive TreeTransition (m : Memory) (key : ClassKey) (ids : List Nat) (op : ClassAction) :
    Except Fault Memory → Prop where
  | change : m.blocks[key.addr.block]? = some (some b) →
      AllowedClassAction b.phase op → TreeReady m ids op → TreeImage m out key ids b op →
      TreeTransition m key ids op (.ok out)
  | invalid : (∀ b, m.blocks[key.addr.block]? = some (some b) → ¬AllowedClassAction b.phase op) →
      TreeTransition m key ids op (.error (.unsupported "invalid class lifetime transition"))
  | incomplete : m.blocks[key.addr.block]? = some (some b) →
      AllowedClassAction b.phase op → ¬TreeReady m ids op →
      TreeTransition m key ids op (.error (.unsupported "incomplete class member initialization"))

end Memory

end Theseus
