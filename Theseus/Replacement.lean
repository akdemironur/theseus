import Theseus.ObjectStorage
import Theseus.MemoryRules

namespace Theseus.Memory

def intSlot? (m : Memory) (id : String) : Option (Addr × Block) := do
  let .ok (.loc a) := m.lookup id | none
  let some b ← m.blocks[a.block]? | none
  let some .int := b.ty | none
  if m.inConstant = false ∧ a.block ≠ 0 ∧ a.index = 0 ∧ b.localDecl = some id ∧
      b.storage = .auto ∧ b.position = none ∧ b.scalarPrefix = none ∧ b.arraySite = none ∧ b.size = 1 then
    some (a, b)
  else none

theorem intSlot_iff {id : String} : m.intSlot? id = some (a, b) ↔ IntSlot m id a b := by
  constructor
  · intro h
    unfold intSlot? at h
    split at h <;> try contradiction
    rename_i x hx
    rcases hb : m.blocks[x.block]? with _ | (_ | y) <;> simp [hb] at h
    split at h <;> try contradiction
    rename_i ht
    split at h <;> try contradiction
    rename_i ok
    cases h
    obtain ⟨runtime, nz, start, owner, kind, whole, scalar, direct, size⟩ := ok
    exact ⟨runtime, hx, nz, start, hb, owner, kind, whole, scalar, direct, size, ht⟩
  · rintro ⟨runtime, hx, nz, start, hb, owner, kind, whole, scalar, direct, size, ht⟩
    simp [intSlot?, hx, hb, ht, runtime, nz, start, owner, kind, whole, scalar, direct, size]

def changeScalar (m : Memory) (id : String) (action : ScalarAction) :
    Except Fault (Memory × Addr) := do
  let some (a, b) := m.intSlot? id
    | throw (.unsupported "expected a complete automatic int")
  let cleared := {b with cells := ∅, fill := .uninit}
  let next ← match action, b.phase with
    | .destroy, .live => pure {cleared with phase := .ended}
    | .reuse, .live | .reuse, .ended =>
      pure {cleared with phase := .reserved, generation := b.generation + 1}
    | _, _ => throw (.unsupported "invalid scalar lifetime transition")
  return ({m with blocks := m.blocks.setIfInBounds a.block (some next)}, a)

theorem scalarTransition_iff {id : String} :
    ScalarTransition m id action result ↔ m.changeScalar id action = result := by
  constructor
  · intro h
    cases h with
    | destroy slot phase => simp [changeScalar, intSlot_iff.mpr slot, phase]; rfl
    | reuse slot phase =>
      rcases phase with phase | phase <;> simp [changeScalar, intSlot_iff.mpr slot, phase] <;> rfl
    | absent no =>
      have hn : m.intSlot? id = none := by
        rcases h : m.intSlot? id with _ | ⟨a, b⟩
        · rfl
        · exact (no a b (intSlot_iff.mp h)).elim
      simp [changeScalar, hn]; rfl
    | @inactive action a b slot dead no =>
      cases action <;> cases hp : b.phase <;>
        simp_all [changeScalar, intSlot_iff.mpr slot] <;> rfl
  · rintro rfl
    rcases h : m.intSlot? id with _ | ⟨a, b⟩
    · simp only [changeScalar, h]
      exact .absent (by intro a b slot; simpa [h] using intSlot_iff.mpr slot)
    have slot := intSlot_iff.mp h
    cases action <;> cases hp : b.phase <;> simp only [changeScalar, h, hp]
    all_goals first
      | exact .destroy slot hp
      | exact .reuse slot (.inl hp)
      | exact .reuse slot (.inr hp)
      | exact .inactive slot (by simp [hp]) (by simp [hp])

/-- A transparent replacement keeps every old binding (including
    references), the cleanup stack and all other allocations unchanged. -/
structure SlotFrame (m out : Memory) (a : Addr) : Prop where
  scopes : out.scopes = m.scopes
  size : out.blocks.size = m.blocks.size
  other : ∀ j, j ≠ a.block → out.blocks[j]? = m.blocks[j]?

theorem SlotFrame.lookup {m out : Memory} {a : Addr} (h : SlotFrame m out a) (name : String) :
    out.lookup name = m.lookup name := by simp [Memory.lookup, h.scopes]

theorem SlotFrame.trans (h : SlotFrame m mid a) (h' : SlotFrame mid out a) : SlotFrame m out a :=
  ⟨h'.scopes.trans h.scopes, h'.size.trans h.size,
   fun j hj => (h'.other j hj).trans (h.other j hj)⟩

/-- A generation identifies an object at a stable storage coordinate.
    No live identity exists between destruction and initialization. -/
def liveScalar? (m : Memory) (id : String) : Option (Addr × Nat) := do
  let (a, b) ← m.intSlot? id
  if b.phase = .live then some (a, b.generation) else none

theorem IntSlot.update {id : String} (slot : IntSlot m id a b) (p : Phase) (g : Nat)
    (cells : Std.TreeMap Nat Value) (fill : Value) :
    let next := {b with phase := p, generation := g, cells, fill}
    let out := {m with blocks := m.blocks.setIfInBounds a.block (some next)}
    IntSlot out id a next ∧ SlotFrame m out a := by
  have bound := (Array.getElem?_eq_some_iff.mp slot.block).choose
  exact ⟨⟨slot.runtime, slot.name, slot.nonnull, slot.start, by simp [bound],
    slot.owner, slot.kind, slot.whole, slot.scalar, slot.direct, slot.size, slot.type⟩,
    ⟨rfl, by simp, fun j hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)⟩⟩

theorem IntSlot.clear {id : String} (slot : IntSlot m id a b) (p : Phase) (g : Nat) :
    let next := {b with phase := p, generation := g, cells := ∅, fill := .uninit}
    let out := {m with blocks := m.blocks.setIfInBounds a.block (some next)}
    IntSlot out id a next ∧ SlotFrame m out a :=
  slot.update p g ∅ .uninit

theorem changeScalar_spec {id : String} (h : m.changeScalar id action = .ok (out, a)) :
    ∃ b next, IntSlot m id a b ∧ IntSlot out id a next ∧ SlotFrame m out a ∧
      next.phase = (if action = .reuse then .reserved else .ended) ∧
      next.generation = (if action = .reuse then b.generation + 1 else b.generation) ∧
      next.cells = ∅ ∧ next.fill = .uninit := by
  cases scalarTransition_iff.mpr h with
  | destroy slot _ =>
    obtain ⟨hs, hf⟩ := slot.clear .ended _
    exact ⟨_, _, slot, hs, hf, rfl, rfl, rfl, rfl⟩
  | reuse slot _ =>
    obtain ⟨hs, hf⟩ := slot.clear .reserved _
    exact ⟨_, _, slot, hs, hf, rfl, rfl, rfl, rfl⟩

def cancelPlacement (m : Memory) (id : String) (a : Addr) : Except Fault Memory :=
  match m.intSlot? id with
  | none => .error (.unsupported "invalid placement destination")
  | some (dest, b) =>
    if dest ≠ a then .error (.unsupported "invalid placement destination")
    else if b.phase ≠ .reserved then .error (.unsupported "placement destination is not reserved")
    else .ok {m with
      blocks := m.blocks.setIfInBounds a.block
        (some {b with phase := .ended, cells := ∅, fill := .uninit})}

theorem cancelPlacement_iff {id : String} :
    CancelPlacement m id a result ↔ m.cancelPlacement id a = result := by
  constructor
  · intro h
    cases h with
    | cancel slot phase | inactive slot phase =>
      simp [cancelPlacement, intSlot_iff.mpr slot, phase]
    | absent missing =>
      rcases h : m.intSlot? id with _ | ⟨dest, b⟩
      · simp [cancelPlacement, h]
      have ne : dest ≠ a := fun eq => missing b (eq ▸ intSlot_iff.mp h)
      simp [cancelPlacement, h, ne]
  · rintro rfl
    rcases h : m.intSlot? id with _ | ⟨dest, b⟩
    · simp only [cancelPlacement, h]
      exact .absent (by intro b slot; simpa [h] using intSlot_iff.mpr slot)
    by_cases eq : dest = a
    · subst dest
      by_cases phase : b.phase = .reserved
      · simp [cancelPlacement, h, phase]
        exact .cancel (intSlot_iff.mp h) phase
      · simp [cancelPlacement, h, phase]
        exact .inactive (intSlot_iff.mp h) phase
    · simp [cancelPlacement, h, eq]
      exact .absent (by intro b slot; simpa [h, eq] using intSlot_iff.mpr slot)

/-- Cancellation clears only the reserved slot. It neither releases its
    block nor advances the generation allocated by the failed attempt. -/
theorem cancelPlacement_spec {m out : Memory} {id : String}
    (h : m.cancelPlacement id a = .ok out) :
    ∃ b next, IntSlot m id a b ∧ IntSlot out id a next ∧ SlotFrame m out a ∧
      b.phase = .reserved ∧ next.phase = .ended ∧ next.generation = b.generation ∧
      next.cells = ∅ ∧ next.fill = .uninit := by
  cases cancelPlacement_iff.mpr h with
  | cancel slot phase =>
    obtain ⟨after, frame⟩ := slot.clear .ended _
    exact ⟨_, _, slot, after, frame, phase, rfl, rfl, rfl, rfl⟩

end Theseus.Memory
