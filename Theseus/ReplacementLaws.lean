import Theseus.ScalarTarget
import Theseus.MemoryLaws

namespace Theseus.Memory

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
  obtain ⟨after, frame⟩ := slot.update b.phase b.generation (b.cells.insert 0 (.num n)) b.fill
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
  obtain ⟨after, nextFrame⟩ := slot.clear .reserved (ended.generation + 1)
  exact ⟨b, _, _, before, scalarTransition_iff.mp (.reuse slot (.inr phase)),
    after, rfl, congrArg Nat.succ gen, frame.trans nextFrame⟩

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
  simp only [changeSelected, scalarOwner?, localOwner_alias same]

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
