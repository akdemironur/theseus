import Theseus.Unions
import Theseus.Replacement

namespace Theseus.UnionData

def read (u : UnionData) (field : String) : Option Int := do
  let (selected, value) ← u.active
  if selected = field then some value else none

def store (u : UnionData) (field : String) (n : Int) : UnionData :=
  let same := u.active.map Prod.fst = some field
  { u with generation := if same then u.generation else u.generation + 1,
           active := some (field, n) }

theorem store_fields (u : UnionData) (field : String) (n : Int) :
    (u.store field n).fields = u.fields := rfl

theorem read_iff : Read u field out ↔ u.read field = out := by
  constructor
  · intro h
    cases h with
    | live h | empty h => simp [read, h]
    | other h ne => simp [read, h, ne]
  · rintro rfl
    rcases h : u.active with _ | ⟨previous, n⟩
    · simp only [read, h]
      exact .empty h
    by_cases eq : previous = field
    · subst previous
      simpa [read, h] using Read.live h
    · simpa [read, h, eq] using Read.other h eq

theorem store_iff : Store u field n out ↔ u.store field n = out := by
  constructor
  · intro h
    cases h with
    | first h | write h => simp [store, h]
    | switch h ne => simp [store, h, ne]
  · rintro rfl
    rcases h : u.active with _ | ⟨previous, old⟩
    · simpa [store, h] using Store.first (field := field) (n := n) h
    by_cases eq : previous = field
    · subst previous
      simpa [store, h] using Store.write (n := n) h
    · simpa [store, h, eq] using Store.switch (n := n) h eq

variable {u : UnionData}

theorem read_some_iff : u.read field = some n ↔ u.active = some (field, n) := by
  rw [← read_iff]
  exact ⟨fun h => by cases h; assumption, Read.live⟩

theorem exclusive (ha : u.read a = some x) (hb : u.read b = some y) : a = b ∧ x = y :=
  Prod.mk.inj (Option.some.inj ((read_some_iff.mp ha).symm.trans (read_some_iff.mp hb)))

theorem read_store (u : UnionData) (field : String) (n : Int) :
    (u.store field n).read field = some n :=
  read_some_iff.mpr rfl

theorem read_other (u : UnionData) (n : Int) (ne : field ≠ other) :
    (u.store field n).read other = none :=
  read_iff.mp (.other rfl ne)

theorem overwrite (h : u.read field = some old) (n : Int) :
    (u.store field n).generation = u.generation := by
  simp [store, read_some_iff.mp h]

theorem activate (h : u.read field = none) (n : Int) :
    (u.store field n).generation = u.generation + 1 := by
  cases read_iff.mpr h with
  | empty h => simp [store, h]
  | other h ne => simp [store, h, ne]

/-- Switching away from a field and then reactivating it never restores
    the earlier member identity, even if both values are identical. -/
theorem reactivate (h : u.read field = some old) (ne : field ≠ other) (n m : Int) :
    ((u.store other n).store field m).generation = u.generation + 2 := by
  rw [activate (read_other u n ne.symm), activate (read_iff.mp (.other (read_some_iff.mp h) ne))]

end Theseus.UnionData

namespace Theseus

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
  simp only [Memory.unionSlot, Theseus.unionAddr] at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  rename_i he
  cases found
  simp [Theseus.unionData, Bind.bind, Except.bind] at he
  split at he <;> try contradiction
  split at he <;> try contradiction
  split at he <;> cases he
  exact ⟨rfl, rfl⟩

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
