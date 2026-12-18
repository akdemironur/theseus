import Theseus.ClassStorage

namespace Theseus.Memory

/-- The first construction of a member still allocates its fields.
    Replacement has already reserved an entire tree of member storage. -/
inductive RetainedMember (m : Memory) (slot : Option Addr) : Addr → Block → Prop where
  | retained : slot = some a → m.blocks[a.block]? = some (some b) →
      b.storage = .member → b.generation ≠ 0 → RetainedMember m slot a b

def retainedMember? (m : Memory) (slot : Option Addr) : Option (Addr × Block) := do
  let a ← slot
  let some b ← m.blocks[a.block]? | none
  if b.storage = .member ∧ b.generation ≠ 0 then some (a, b) else none

theorem retainedMember_iff :
    RetainedMember m slot a b ↔ m.retainedMember? slot = some (a, b) := by
  constructor
  · rintro ⟨rfl, present, storage, gen⟩
    simp [retainedMember?, present, storage, gen]
  · cases slot with
    | none => simp [retainedMember?]
    | some x =>
      rcases h : m.blocks[x.block]? with _ | (_ | c) <;> simp [retainedMember?, h]
      rintro storage gen rfl rfl
      exact .retained rfl h storage gen

private def ordinaryReserved (b : Block) : Bool :=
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

private def memberType? (ty : Option Ty) (records : List Record) : Option Record :=
  match ty with
  | some (.record name) => records.find? (·.name == name)
  | _ => none

def reentryShape (m : Memory) (a : Addr) (b : Block) (fields : List Param) (r : Record) : Bool :=
  a.block != 0 && a.index == 0 && ordinaryReserved b && b.ty == some (.record r.name) &&
    r.fields == fields && r.virtuals.isEmpty && !r.virtualDtor && m.reentryFields a b fields

/-- [class.base.init], [basic.life]/8. Only an ordinary owned member can
    reuse its reserved fields. No array attachment or base adjustment occurs. -/
structure MemberSite (m : Memory) (a : Addr) (b : Block) (fields : List Param)
    (ty : Option Ty) (records : List Record) (destination baseOwner : Option Value)
    (s : Scope) (ss : List Scope) (r : Record) : Prop where
  scopes : m.scopes = s :: ss
  ordinary : destination = none
  member : baseOwner = none
  record : memberType? ty records = some r
  shape : m.reentryShape a b fields r = true

def memberSite? (m : Memory) (a : Addr) (b : Block) (fields : List Param)
    (ty : Option Ty) (records : List Record) (destination baseOwner : Option Value) :
    Option (Scope × List Scope × Record) := do
  let s :: ss := m.scopes | none
  let r ← memberType? ty records
  if destination.isNone ∧ baseOwner.isNone ∧ m.reentryShape a b fields r then
    some (s, ss, r)
  else none

theorem memberSite_iff :
    MemberSite m a b fields ty records destination baseOwner s ss r ↔
    m.memberSite? a b fields ty records destination baseOwner = some (s, ss, r) := by
  constructor
  · rintro ⟨hs, hd, hb, hr, valid⟩
    simp [memberSite?, hs, hd, hb, hr, valid]
  · cases hs : m.scopes with
    | nil => simp [memberSite?, hs]
    | cons t ts =>
      cases hr : memberType? ty records with
      | none => simp [memberSite?, hs, hr]
      | some rec' =>
        simp [memberSite?, hs, hr]
        rintro hd hb valid rfl rfl rfl
        exact ⟨hs, hd, hb, hr, valid⟩

def memberKey (a : Addr) (r : Record) : ClassKey := ⟨a, "", r.name, r.dtor.getD ""⟩

/-- A valid retained site always admits the transition to construction.
    The executable's error branch cannot occur after this check. -/
theorem MemberSite.start
    (site : MemberSite m a b fields ty records destination baseOwner s ss r)
    (old : RetainedMember m slot a b) (z : Bool) :
    ClassTransition m (memberKey a r) (.start z)
      (.ok (m.editClass (memberKey a r) b (.start z))) := by
  have phase : b.phase = .reserved := by
    have valid := site.shape
    cases eq : b.phase <;> first | rfl | simp [reentryShape, ordinaryReserved, eq] at valid
  cases old with
  | retained _ present _ _ =>
    refine .change (b := b) present ?_ ((classImage_iff present).mpr rfl)
    rw [phase]
    exact .beginCtor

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

inductive BeginRecord (m : Memory) (fields : List Param) (ty : Option Ty)
    (records : List Record) (destination baseOwner : Option Value) (zeroed : Bool)
    (slot : Option Addr) : Except Fault (Memory × Value) → Prop where
  | ordinary : (∀ a b, ¬ RetainedMember m slot a b) →
      m.record fields ty records destination baseOwner zeroed slot = result →
      BeginRecord m fields ty records destination baseOwner zeroed slot result
  | invalid : RetainedMember m slot a b →
      (∀ s ss r, ¬ MemberSite m a b fields ty records destination baseOwner s ss r) →
      BeginRecord m fields ty records destination baseOwner zeroed slot
        (.error (.unsupported "invalid retained member destination"))
  | reenter : RetainedMember m slot a b →
      MemberSite m a b fields ty records destination baseOwner s ss r →
      ClassTransition m (memberKey a r) (.start zeroed) (.ok next) →
      BeginRecord m fields ty records destination baseOwner zeroed slot
        (.ok (next.claimMember a s ss, .loc a))

theorem beginRecord_iff :
    BeginRecord m fields ty records destination baseOwner zeroed slot result ↔
    m.beginRecord fields ty records destination baseOwner zeroed slot = result := by
  constructor
  · intro h
    cases h with
    | ordinary fresh out =>
      rcases hs : m.retainedMember? slot with _ | ⟨a,b⟩
      · simpa [beginRecord, hs] using out
      · exact (fresh a b (retainedMember_iff.mpr hs)).elim
    | invalid retained invalid =>
      rename_i a b
      rcases hs : m.memberSite? a b fields ty records destination baseOwner with _ | ⟨s,ss,r⟩
      · simp [beginRecord, retainedMember_iff.mp retained, hs]
      · exact (invalid s ss r (memberSite_iff.mpr hs)).elim
    | reenter retained valid step =>
      simp [beginRecord, retainedMember_iff.mp retained, memberSite_iff.mp valid,
        classTransition_iff.mp step]
  · rintro rfl
    unfold beginRecord
    rcases hs : m.retainedMember? slot with _ | ⟨a,b⟩
    · exact .ordinary (by simp [retainedMember_iff, hs]) rfl
    dsimp only
    have retained := retainedMember_iff.mpr hs
    rcases ht : m.memberSite? a b fields ty records destination baseOwner with _ | ⟨s,ss,r⟩
    · refine .invalid retained ?_
      simp [memberSite_iff, ht]
    dsimp only
    have valid := memberSite_iff.mpr ht
    have step := valid.start retained zeroed
    rw [classTransition_iff.mp step]
    exact .reenter retained valid step

/-- Starting a retained member claims rollback in the current scope.
    Every generation and field coordinate stays fixed. The owner's phase
    changes, and only its direct ordinary fields receive the selected fill.
    Deeper descendants wait for their own containing constructor. -/
theorem BeginRecord.retained_frame {m out : Memory}
    (h : BeginRecord m fields ty records destination baseOwner z slot (.ok (out, v)))
    (old : RetainedMember m slot a b) :
    v = .loc a ∧ out.blocks.size = m.blocks.size ∧
    (∃ s ss, m.scopes = s :: ss ∧ out.scopes = {s with owned := a.block :: s.owned} :: ss) ∧
    out.blocks[a.block]? = some (some {b with phase := .constructing, zeroed := z}) ∧
    (∀ j c, j ≠ a.block → ownsField b j = true → m.blocks[j]? = some (some c) →
      out.blocks[j]? = some (some {c with
        zeroed := z,
        fill := if z then zero (c.ty.getD .int) else .uninit})) ∧
    ∀ j, j ≠ a.block → ownsField b j = false → out.blocks[j]? = m.blocks[j]? := by
  cases h with
  | ordinary fresh _ => exact (fresh _ _ old).elim
  | reenter new site step =>
    have same := (retainedMember_iff.mp new).symm.trans (retainedMember_iff.mp old)
    cases same
    cases old with
    | retained _ present _ _ =>
      cases step with
      | change hb _ image =>
        simp only [memberKey] at hb
        have same := hb.symm.trans present
        cases same
        refine ⟨rfl, ?_, ⟨_, _, site.scopes, rfl⟩, image.root, ?_, image.other⟩
        · rw [← (classImage_iff hb).mp image]
          simp [claimMember, editClass]
        intro j c ne owned current
        simpa only [claimMember, classField, current, Option.map_some] using image.members j ne owned

end Theseus.Memory
