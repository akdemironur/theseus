import Theseus.Memory

namespace Theseus.Memory

/-- The frontend checks the original qualification and selected allocation
    function. The store independently checks the declaration identity,
    complete extent and storage kind. Even int[1] lacks this authority. -/
structure IntSlot (m : Memory) (id : String) (a : Addr) (b : Block) : Prop where
  runtime : m.inConstant = false
  name : m.lookup id = .ok (.loc a)
  nonnull : a.block ≠ 0
  start : a.index = 0
  block : m.blocks[a.block]? = some (some b)
  owner : b.scalarDecl = some id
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

def intSlot? (m : Memory) (id : String) : Option (Addr × Block) := do
  let .ok (.loc a) := m.lookup id | none
  let some b ← m.blocks[a.block]? | none
  let some .int := b.ty | none
  if m.inConstant = false ∧ a.block ≠ 0 ∧ a.index = 0 ∧ b.scalarDecl = some id ∧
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

private theorem update_slot {id : String} (slot : IntSlot m id a b) (p : Phase) (g : Nat)
    (cells : Std.TreeMap Nat Value) (fill : Value) :
    let next := {b with phase := p, generation := g, cells, fill}
    let out := {m with blocks := m.blocks.setIfInBounds a.block (some next)}
    IntSlot out id a next ∧ SlotFrame m out a := by
  have bound := (Array.getElem?_eq_some_iff.mp slot.block).choose
  exact ⟨⟨slot.runtime, slot.name, slot.nonnull, slot.start, by simp [bound],
    slot.owner, slot.kind, slot.whole, slot.scalar, slot.direct, slot.size, slot.type⟩,
    ⟨rfl, by simp, fun j hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)⟩⟩

private theorem clear_slot {id : String} (slot : IntSlot m id a b) (p : Phase) (g : Nat) :
    let next := {b with phase := p, generation := g, cells := ∅, fill := .uninit}
    let out := {m with blocks := m.blocks.setIfInBounds a.block (some next)}
    IntSlot out id a next ∧ SlotFrame m out a :=
  update_slot slot p g ∅ .uninit

theorem changeScalar_spec {id : String} (h : m.changeScalar id action = .ok (out, a)) :
    ∃ b next, IntSlot m id a b ∧ IntSlot out id a next ∧ SlotFrame m out a ∧
      next.phase = (if action = .reuse then .reserved else .ended) ∧
      next.generation = (if action = .reuse then b.generation + 1 else b.generation) ∧
      next.cells = ∅ ∧ next.fill = .uninit := by
  cases scalarTransition_iff.mpr h with
  | destroy slot _ =>
    obtain ⟨hs, hf⟩ := clear_slot slot .ended _
    exact ⟨_, _, slot, hs, hf, rfl, rfl, rfl, rfl⟩
  | reuse slot _ =>
    obtain ⟨hs, hf⟩ := clear_slot slot .reserved _
    exact ⟨_, _, slot, hs, hf, rfl, rfl, rfl, rfl⟩

theorem changeScalar_gap {m out : Memory} {id : String} (h : m.changeScalar id action = .ok (out, a)) (v : Value) :
    out.liveScalar? id = none ∧ out.address (.loc a) = .ok (.ptr a) ∧
    out.load (.loc a) = .error (.ub "object outside its lifetime") ∧
    out.write (.loc a) v = .error (.ub "object outside its lifetime") := by
  obtain ⟨_, next, _, t, _, phase, _⟩ := changeScalar_spec h
  have dead : next.phase ≠ .live := by rw [phase]; split <;> decide
  exact ⟨by simp [liveScalar?, intSlot_iff.mpr t, dead],
    inactive_scalar t.block t.nonnull t.start t.size t.scalar t.direct dead v⟩

private theorem complete_replacement {id : String}
    (h : m.changeScalar id .reuse = .ok (mid, a)) (v : Value) :
    ∃ b out, IntSlot m id a b ∧ mid.initScalar a v = .ok out ∧
      out.liveScalar? id = some (a, b.generation + 1) ∧
      SlotFrame m out a ∧ out.address (.loc a) = .ok (.ptr a) ∧
      out.load (.loc a) = (match v with
        | .uninit => .error (.ub "read of indeterminate value")
        | x => .ok x) := by
  obtain ⟨b, next, before, slot, frame, phase, gen, _⟩ := changeScalar_spec h
  obtain ⟨out, init, stored⟩ := initScalar_ready slot.block slot.nonnull slot.start
    slot.size slot.scalar phase v
  obtain ⟨_, _, scopes, size, addr, value, _, other⟩ := initScalar_effect init
  have preserved : SlotFrame mid out a := ⟨scopes, size, other⟩
  have live : IntSlot out id a {next with phase := .live, cells := next.cells.insert 0 v} :=
    ⟨by simpa [inConstant, constantFloor, scopes] using slot.runtime,
      (preserved.lookup id).trans slot.name, slot.nonnull, slot.start, stored, slot.owner,
      slot.kind, slot.whole, slot.scalar, slot.direct, slot.size, slot.type⟩
  exact ⟨b, out, before, init, by simp [liveScalar?, intSlot_iff.mpr live, gen],
    frame.trans preserved, addr.trans (changeScalar_gap h .unit).2.1, value⟩

/-- A successful reservation admits initialization with any supplied integer.
    The new live object has the old address and a strictly later generation.
    All existing names continue to resolve as before, and a read through
    the old coordinate observes the value of the replacement. -/
theorem transparent_replacement {id : String}
    (h : m.changeScalar id .reuse = .ok (mid, a)) (n : Int) :
    ∃ b out, IntSlot m id a b ∧ mid.initScalar a (.num n) = .ok out ∧
      out.liveScalar? id = some (a, b.generation + 1) ∧
      SlotFrame m out a ∧ out.address (.loc a) = .ok (.ptr a) ∧
      out.load (.loc a) = .ok (.num n) :=
  complete_replacement h (.num n)

/-- [expr.new]/22.1, [dcl.init]/7.3, [basic.indet]/1–2. With no initializer,
    the new int is live but indeterminate. Reuse ended the old lifetime
    before initialization (CWG 2721, see also the discussion in CWG 1997). -/
theorem default_replacement {id : String}
    (h : m.changeScalar id .reuse = .ok (mid, a)) :
    ∃ b out, IntSlot m id a b ∧ mid.initScalar a .uninit = .ok out ∧
      out.liveScalar? id = some (a, b.generation + 1) ∧
      SlotFrame m out a ∧ out.address (.loc a) = .ok (.ptr a) ∧
      out.load (.loc a) = .error (.ub "read of indeterminate value") :=
  complete_replacement h .uninit

/-- An ordinary store supplies a value to a live int without replacing
    it. There is no premise requiring a determinate previous value. -/
theorem liveScalar_write {m : Memory} {id : String}
    (live : m.liveScalar? id = some (a, g)) (n : Int) :
    ∃ out, m.write (.loc a) (.num n) = .ok out ∧ out.liveScalar? id = some (a, g) ∧
      SlotFrame m out a ∧ out.address (.loc a) = .ok (.ptr a) ∧
      out.load (.loc a) = .ok (.num n) := by
  rcases hs : m.intSlot? id with _ | ⟨dest, b⟩ <;> simp [liveScalar?, hs] at live
  obtain ⟨phase, rfl, rfl⟩ := live
  have slot := intSlot_iff.mp hs
  obtain ⟨write, addr⟩ := writeScalar_ready slot.block slot.nonnull slot.start slot.size
    slot.scalar slot.direct phase (.num n)
  obtain ⟨after, frame⟩ := update_slot slot b.phase b.generation (b.cells.insert 0 (.num n)) b.fill
  exact ⟨_, write, by rw [liveScalar?, intSlot_iff.mpr after]; simp [phase], frame, addr,
    load_write write (by simp)⟩

/-- [basic.life]/8. An old reference names the indeterminate replacement
    and can supply its first value. The write leaves its generation intact. -/
theorem default_replacement_alias {m mid out : Memory} {id alias : String}
    (reserve : m.changeScalar id .reuse = .ok (mid, a))
    (init : mid.initScalar a .uninit = .ok out)
    (binding : m.lookup alias = .ok (.loc a)) (n : Int) :
    out.lookup alias = .ok (.loc a) ∧
    out.load (.loc a) = .error (.ub "read of indeterminate value") ∧
    ∃ written, out.write (.loc a) (.num n) = .ok written ∧
      written.lookup alias = .ok (.loc a) ∧ written.liveScalar? id = out.liveScalar? id ∧
      SlotFrame m written a ∧ written.load (.loc a) = .ok (.num n) := by
  obtain ⟨_, _, _, done, live, frame, _, read⟩ := default_replacement reserve
  rw [init] at done
  cases done
  obtain ⟨_, write, same, stable, _, value⟩ := liveScalar_write live n
  have both := frame.trans stable
  exact ⟨(frame.lookup alias).trans binding, read, _, write, (both.lookup alias).trans binding,
    same.trans live.symm, both, value⟩

/-- Replacing a live object directly advances its generation exactly once.
    This law can be applied again to the resulting live object. -/
theorem generation_succ {m mid out : Memory} {id : String}
    (before : m.liveScalar? id = some (a, g))
    (reserve : m.changeScalar id .reuse = .ok (mid, a))
    (init : mid.initScalar a (.num n) = .ok out) :
    out.liveScalar? id = some (a, g + 1) := by
  obtain ⟨b, out', old, done, current, _⟩ := transparent_replacement reserve n
  rw [init] at done
  cases done
  simp [liveScalar?, intSlot_iff.mpr old] at before
  exact before.2 ▸ current

/-- Released storage is never a candidate, even if a stale name remains. -/
theorem no_revival {m out : Memory} {id : String}
    (released : m.blocks[a.block]? = some none) :
    m.changeScalar id action ≠ .ok (out, a) := by
  intro h
  obtain ⟨_, _, slot, _⟩ := changeScalar_spec h
  have live := slot.block
  simp [released] at live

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
    obtain ⟨after, frame⟩ := clear_slot slot .ended _
    exact ⟨_, _, slot, after, frame, phase, rfl, rfl, rfl, rfl⟩

/-- Designating the storage remains possible. An ordinary access cannot
    start the lifetime of a replacement. -/
theorem cancelPlacement_gap {m out : Memory} {id : String}
    (h : m.cancelPlacement id a = .ok out) (v : Value) :
    out.liveScalar? id = none ∧ out.address (.loc a) = .ok (.ptr a) ∧
    out.load (.loc a) = .error (.ub "object outside its lifetime") ∧
    out.write (.loc a) v = .error (.ub "object outside its lifetime") := by
  obtain ⟨_, next, _, slot, _, _, phase, _⟩ := cancelPlacement_spec h
  have dead : next.phase ≠ .live := by simp [phase]
  exact ⟨by simp [liveScalar?, intSlot_iff.mpr slot, dead],
    inactive_scalar slot.block slot.nonnull slot.start slot.size slot.scalar slot.direct dead v⟩

/-- A reference bound before the throw still designates the same storage. -/
theorem cancelPlacement_alias {m out : Memory} {id alias : String}
    (h : m.cancelPlacement id a = .ok out) (binding : m.lookup alias = .ok (.loc a)) :
    out.lookup alias = .ok (.loc a) ∧ out.address (.loc a) = .ok (.ptr a) := by
  obtain ⟨_, _, _, _, frame, _⟩ := cancelPlacement_spec h
  exact ⟨(frame.lookup alias).trans binding, (cancelPlacement_gap h .unit).2.1⟩

/-- A throw immediately after the placement allocation can always cancel
    the reservation at the address returned by that allocation. -/
theorem reuse_cancelPlacement {m mid : Memory} {id : String}
    (h : m.changeScalar id .reuse = .ok (mid, a)) :
    ∃ out, mid.cancelPlacement id a = .ok out := by
  obtain ⟨_, _, _, slot, _, phase, _⟩ := changeScalar_spec h
  exact ⟨_, cancelPlacement_iff.mp (.cancel slot phase)⟩

/-- Retrying after a throw reserves a fresh generation at exactly the
    failed coordinates, preserving every intervening alias and other slot. -/
theorem cancelPlacement_reuse {m out : Memory} {id : String}
    (h : m.cancelPlacement id a = .ok out) :
    ∃ b again next, IntSlot m id a b ∧ out.changeScalar id .reuse = .ok (again, a) ∧
      IntSlot again id a next ∧ next.phase = .reserved ∧
      next.generation = b.generation + 1 ∧ SlotFrame m again a := by
  obtain ⟨b, ended, before, slot, frame, _, phase, gen, _⟩ := cancelPlacement_spec h
  obtain ⟨after, nextFrame⟩ := clear_slot slot .reserved (ended.generation + 1)
  exact ⟨b, _, _, before, scalarTransition_iff.mp (.reuse slot (.inr phase)),
    after, rfl, congrArg Nat.succ gen, frame.trans nextFrame⟩

end Theseus.Memory
