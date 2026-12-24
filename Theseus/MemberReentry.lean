import Theseus.ObjectStorage

namespace Theseus.Memory

def retainedMember? (m : Memory) (slot : Option Addr) : Option (Addr × Block) := do
  let a ← slot
  let some b ← m.blocks[a.block]? | none
  if b.storage = .member ∧ b.generation ≠ 0 then some (a, b) else none

protected def ordinaryReserved (b : Block) : Bool :=
  b.storage == .member && decide (b.phase = .reserved) && b.generation != 0 &&
    b.size == 1 && b.position.isSome && b.destructor.isNone && b.owedAt.isNone &&
    b.localDecl.isNone && b.derivedRoot.isNone && b.elements.isNone && b.variants.isNone &&
    b.arraySite.isNone && b.rowSite.isNone && b.pending.isNone && b.whole.isNone &&
    b.scalarPrefix.isNone

/-- The reservation cleared reference bindings and destructor registrations,
    but retained every ordinary field at the same parent and byte offset. -/
def reentryFields (m : Memory) (a : Addr) (b : Block) (fields : List Param) : Bool :=
  b.fields.length == fields.length && (b.fields.zip fields).all fun (f, p) =>
    f.id == p.id && f.isRef == p.isRef && !p.id.startsWith "base:" &&
    !p.id.startsWith "virtual:" &&
    if f.isRef then f.binding.isNone && scalarElement p.ty
    else (m.ordinaryChild a f p).any fun (_, c) =>
      c.phase == .reserved && c.generation == b.generation && c.destructor.isNone && c.owedAt.isNone &&
      match p.ty with
      | .record _ => true
      | t => scalarElement t && c.fields.isEmpty

protected def memberType? (ty : Option Ty) (records : List Record) : Option Record :=
  match ty with
  | some (.record name) => records.find? (·.name == name)
  | _ => none

def reentryShape (m : Memory) (a : Addr) (b : Block) (fields : List Param) (r : Record) : Bool :=
  a.block != 0 && a.index == 0 && Memory.ordinaryReserved b && b.ty == some (.record r.name) &&
    r.fields == fields && r.virtuals.isEmpty && !r.virtualDtor && m.reentryFields a b fields

def memberSite? (m : Memory) (a : Addr) (b : Block) (fields : List Param)
    (ty : Option Ty) (records : List Record) (destination baseOwner : Option Value) :
    Option (Scope × List Scope × Record) := do
  let s :: ss := m.scopes | none
  let r ← Memory.memberType? ty records
  if destination.isNone ∧ baseOwner.isNone ∧ m.reentryShape a b fields r then
    some (s, ss, r)
  else none

def memberKey (a : Addr) (r : Record) : ClassKey := ⟨a, "", r.name, r.dtor.getD ""⟩

/-- Like fresh member construction, the current scope owns rollback until
    successful registration and attachment to the containing object. -/
def claimMember (m : Memory) (a : Addr) (s : Scope) (ss : List Scope) : Memory :=
  {m with scopes := {s with owned := a.block :: s.owned} :: ss}

def beginRecord (m : Memory) (fields : List Param) (ty : Option Ty := none)
    (records : List Record := []) (destination : Option Value := none)
    (baseOwner : Option Value := none) (zeroed : Bool := false) (slot : Option Addr := none) :
    Except Fault (Memory × Value) :=
  match m.retainedMember? slot with
  | none => m.record fields ty records destination baseOwner zeroed slot
  | some (a, b) =>
    match m.memberSite? a b fields ty records destination baseOwner with
    | none => .error (.unsupported "invalid retained member destination")
    | some (s, ss, r) =>
      match m.changeClass (memberKey a r) (.start zeroed) with
      | .error f => .error f
      | .ok next => .ok (next.claimMember a s ss, .loc a)

end Theseus.Memory
