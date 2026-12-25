import Theseus.MemberReentry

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

end Theseus.Memory
