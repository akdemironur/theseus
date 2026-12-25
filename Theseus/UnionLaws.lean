import Theseus.UnionData

namespace Theseus.UnionData

theorem store_fields (u : UnionData) (field : String) (n : Int) :
    (u.store field n).fields = u.fields := rfl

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

end Theseus
