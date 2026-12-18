import Theseus.Replacement

namespace Theseus.Memory

/-- [expr.type]/1, [dcl.init.ref] and [basic.life]/5–8. A reference selects
    a storage coordinate. Its declaration and the owning
    declaration must still designate that very same coordinate. No
    lvalue-to-rvalue conversion is required, even in the lifetime gap. -/
inductive ScalarTarget (m : Memory) (name : String) : String → Prop where
  | named {a b} : m.lookup name = .ok (.loc a) → m.blocks[a.block]? = some (some b) →
      b.scalarDecl = some owner → m.lookup owner = .ok (.loc a) → ScalarTarget m name owner

def scalarOwner? (m : Memory) (name : String) : Option String := do
  let .ok (.loc a) := m.lookup name | none
  let some b ← m.blocks[a.block]? | none
  let owner ← b.scalarDecl
  let .ok (.loc p) := m.lookup owner | none
  if p = a then some owner else none

theorem scalarTarget_iff {name owner : String} :
    ScalarTarget m name owner ↔ m.scalarOwner? name = some owner := by
  constructor
  · rintro ⟨hx, hb, ho, hp⟩
    simp [scalarOwner?, hx, hb, ho, hp]
  · intro h
    unfold scalarOwner? at h
    split at h <;> try contradiction
    rename_i a hx
    rcases hb : m.blocks[a.block]? with _ | (_ | b) <;> simp [hb] at h
    cases ho : b.scalarDecl with
    | none => simp [ho] at h
    | some id =>
      simp [ho] at h
      split at h <;> try contradiction
      rename_i p hp
      split at h <;> try contradiction
      rename_i eq
      cases h
      exact .named hx hb ho (eq ▸ hp)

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

def changeSelected (m : Memory) (name : String) (action : ScalarAction) :
    Except Fault (String × Memory × Addr) := do
  let some owner := m.scalarOwner? name | throw (.unsupported "expected a complete automatic int")
  let (out, a) ← m.changeScalar owner action
  return (owner, out, a)

theorem selectedTransition_iff {name : String} :
    SelectedTransition m name action result ↔ m.changeSelected name action = result := by
  constructor
  · intro h
    cases h with
    | change target step | failure target step =>
      simp [changeSelected, scalarTarget_iff.mp target, scalarTransition_iff.mp step]; rfl
    | absent no =>
      have none : m.scalarOwner? name = Option.none := by
        cases h : m.scalarOwner? name with
        | none => rfl
        | some id => exact (no id (scalarTarget_iff.mpr h)).elim
      simp [changeSelected, none]; rfl
  · rintro rfl
    cases h : m.scalarOwner? name with
    | none =>
      simp only [changeSelected, h]
      exact .absent (by intro id target; simpa [h] using scalarTarget_iff.mp target)
    | some id =>
      have target := scalarTarget_iff.mpr h
      rcases hs : m.changeScalar id action with f | ⟨out, a⟩ <;> simp only [changeSelected, h, hs]
      · exact .failure target (scalarTransition_iff.mpr hs)
      · exact .change target (scalarTransition_iff.mpr hs)

/-- A named operation succeeds *exactly* when its binding selects the
    coordinate of a successful owner operation. This rules out redirecting
    a change to another block or even to a different index in this block. -/
theorem selected_success_iff {m out : Memory} {name owner : String} :
    SelectedTransition m name action (.ok (owner, out, a)) ↔
      m.lookup name = .ok (.loc a) ∧ m.changeScalar owner action = .ok (out, a) := by
  constructor
  · rintro ⟨target, step⟩
    have hs := scalarTransition_iff.mp step
    obtain ⟨_, _, slot, _⟩ := changeScalar_spec hs
    cases target with
    | named hx _ _ hp =>
      rw [slot.name] at hp
      cases hp
      exact ⟨hx, hs⟩
  · rintro ⟨hx, hs⟩
    obtain ⟨_, _, slot, _⟩ := changeScalar_spec hs
    exact .change (.named hx slot.block slot.owner slot.name) (scalarTransition_iff.mpr hs)

theorem select_direct {m out : Memory} {name : String}
    (h : m.changeScalar name action = .ok (out, a)) :
    SelectedTransition m name action (.ok (name, out, a)) := by
  obtain ⟨_, _, slot, _⟩ := changeScalar_spec h
  exact selected_success_iff.mpr ⟨slot.name, h⟩

/-- Lookup equality suffices even for inactive, released or missing
    destinations. No choice of source name can bypass a failed check. -/
theorem changeSelected_alias {m : Memory} {name alias : String}
    (same : m.lookup name = m.lookup alias) (action : ScalarAction) :
    m.changeSelected name action = m.changeSelected alias action := by
  simp only [changeSelected, scalarOwner?, same]

/-- An alias cannot start a second reservation or end an unfinished
    lifetime. Reentrant operations on that same pending slot remain
    outside this fragment, regardless of the source declaration ID. -/
theorem selected_reserved {m mid : Memory} {name owner alias : String}
    (h : SelectedTransition m name .reuse (.ok (owner, mid, a)))
    (bound : m.lookup alias = .ok (.loc a)) (action : ScalarAction) :
    SelectedTransition mid alias action
      (.error (.unsupported "invalid scalar lifetime transition")) := by
  obtain ⟨_, _, _, slot, frame, phase, _⟩ := changeScalar_spec (selected_success_iff.mp h).2
  exact .failure (.named ((frame.lookup alias).trans bound) slot.block slot.owner slot.name)
    (.inactive slot (by simp [phase]) (by simp [phase]))

/-- A reference still in scope when the initializer throws may retry
    placement after cancellation. The failed generation stays retired,
    all other allocations are unchanged, and the retry uses the owner. -/
theorem cancelPlacement_selected {m out : Memory} {owner alias : String}
    (h : m.cancelPlacement owner a = .ok out) (bound : m.lookup alias = .ok (.loc a)) :
    ∃ b again next, IntSlot m owner a b ∧
      SelectedTransition out alias .reuse (.ok (owner, again, a)) ∧
      IntSlot again owner a next ∧ next.phase = .reserved ∧
      next.generation = b.generation + 1 ∧ SlotFrame m again a ∧
      again.lookup alias = .ok (.loc a) := by
  obtain ⟨b, again, next, prev, retry, after, phase, gen, frame⟩ := cancelPlacement_reuse h
  exact ⟨b, again, next, prev,
    selected_success_iff.mpr ⟨(cancelPlacement_alias h bound).1, retry⟩,
    after, phase, gen, frame, (frame.lookup alias).trans bound⟩

/-- [basic.life]/2. An inner reference does not acquire storage ownership.
    Removing just its scope leaves a completed replacement accessible from
    the outer scope with the same generation, bindings and value. -/
theorem leave_reference_replacement {m inner mid out : Memory} {alias owner : String}
    (bind : m.enter.bind alias true (.loc a) = .ok inner)
    (reserve : SelectedTransition inner alias .reuse (.ok (owner, mid, a)))
    (init : mid.initScalar a (.num n) = .ok out)
    (distinct : owner ≠ alias) :
    ∃ b, m.blocks[a.block]? = some (some b) ∧ SlotFrame m out.leave a ∧
      out.leave.liveScalar? owner = some (a, b.generation + 1) ∧
      out.leave.load (.loc a) = .ok (.num n) := by
  have scopes : inner.scopes = { names := [(alias, a)] } :: m.scopes := by
    simp [Memory.bind, Bind.bind, Except.bind] at bind
    split at bind <;> try contradiction
    cases bind
    rfl
  obtain ⟨_, blocks⟩ := reference_alias bind
  change inner.blocks = m.blocks at blocks
  obtain ⟨b, live, prev, done, identity, frame, _, read⟩ :=
    transparent_replacement (selected_success_iff.mp reserve).2 n
  rw [init] at done
  cases done
  have state : out.leave = {m with blocks := out.blocks} := by
    simp [leave, frame.scopes, scopes]
  have outer : m.lookup owner = .ok (.loc a) := by
    simpa [lookup, scopes, distinct, Ne.symm distinct] using prev.name
  have after : SlotFrame m out.leave a := by
    rw [state]
    exact ⟨rfl, frame.size.trans (congrArg Array.size blocks),
      fun j hj => (frame.other j hj).trans (by rw [blocks])⟩
  refine ⟨b, by rw [← blocks]; exact prev.block, after, ?_, ?_⟩
  · have same : out.leave.inConstant = out.inConstant := by
      simp [inConstant, constantFloor, after.scopes, frame.scopes, scopes]
    have lookup : out.leave.lookup owner = out.lookup owner :=
      ((after.lookup owner).trans outer).trans ((frame.lookup owner).trans prev.name).symm
    simp only [liveScalar?, intSlot?, same, lookup, show out.leave.blocks = out.blocks by rw [state]]
    exact identity
  · rw [state]
    exact read

end Theseus.Memory
