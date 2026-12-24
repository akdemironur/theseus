import Theseus.MemberReentry
import Theseus.MemoryLaws

namespace Theseus.Memory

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

theorem classAllowed_iff : AllowedClassAction phase op ↔ classAllowed phase op = true := by
  constructor
  · intro h; cases h <;> rfl
  · cases phase <;> cases op <;> intro h <;> first | contradiction | constructor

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

/-- The first construction of a member still allocates its fields.
    Replacement has already reserved an entire tree of member storage. -/
inductive RetainedMember (m : Memory) (slot : Option Addr) : Addr → Block → Prop where
  | retained : slot = some a → m.blocks[a.block]? = some (some b) →
      b.storage = .member → b.generation ≠ 0 → RetainedMember m slot a b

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

/-- [class.base.init], [basic.life]/8. Only an ordinary owned member can
    reuse its reserved fields. No array attachment or base adjustment occurs. -/
structure MemberSite (m : Memory) (a : Addr) (b : Block) (fields : List Param)
    (ty : Option Ty) (records : List Record) (destination baseOwner : Option Value)
    (s : Scope) (ss : List Scope) (r : Record) : Prop where
  scopes : m.scopes = s :: ss
  ordinary : destination = none
  member : baseOwner = none
  record : Memory.memberType? ty records = some r
  shape : m.reentryShape a b fields r = true

theorem memberSite_iff :
    MemberSite m a b fields ty records destination baseOwner s ss r ↔
    m.memberSite? a b fields ty records destination baseOwner = some (s, ss, r) := by
  constructor
  · rintro ⟨hs, hd, hb, hr, valid⟩
    simp [memberSite?, hs, hd, hb, hr, valid]
  · cases hs : m.scopes with
    | nil => simp [memberSite?, hs]
    | cons t ts =>
      cases hr : Memory.memberType? ty records with
      | none => simp [memberSite?, hs, hr]
      | some rec' =>
        simp [memberSite?, hs, hr]
        rintro hd hb valid rfl rfl rfl
        exact ⟨hs, hd, hb, hr, valid⟩

/-- A valid retained site always admits the transition to construction.
    The executable's error branch cannot occur after this check. -/
theorem MemberSite.start
    (site : MemberSite m a b fields ty records destination baseOwner s ss r)
    (old : RetainedMember m slot a b) (z : Bool) :
    ClassTransition m (memberKey a r) (.start z)
      (.ok (m.editClass (memberKey a r) b (.start z))) := by
  have phase : b.phase = .reserved := by
    have valid := site.shape
    cases eq : b.phase <;> first | rfl | simp [reentryShape, Memory.ordinaryReserved, eq] at valid
  cases old with
  | retained _ present _ _ =>
    refine .change (b := b) present ?_ ((classImage_iff present).mpr rfl)
    rw [phase]
    exact .beginCtor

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
