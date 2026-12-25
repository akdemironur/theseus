import Theseus.MemoryOps

namespace Theseus.Memory

theorem constantContext_active (m : Memory) : m.constantContext.inConstant = true := by
  simp [constantContext, inConstant, constantFloor]

theorem relative_self (m : Memory) (a : Addr) :
    m.relative a a = some (a.index, a.index) := by simp [relative]

theorem completed_iff : m.completed? obj = some t ↔ Completed m obj t := by
  constructor
  · intro h
    cases obj <;> try contradiction
    rename_i a
    cases hs : m.scopes with
    | nil => simp [completed?, hs] at h
    | cons scope rest =>
      rcases hb : m.blocks[a.block]? with _ | (_ | b) <;> simp [completed?, hs, hb] at h
      obtain ⟨⟨nz, first, single, root, auto, live, owned⟩, h⟩ := h
      cases hd : scope.exits.find? (exitsAt a) <;> simp [hd] at h
      cases h
      exact ⟨rfl, hs, hb, nz, first, single, root, auto, live, owned, by simp [hd]⟩
  · cases t
    rintro ⟨rfl, hs, hb, nz, first, single, root, auto, live, owned, hd⟩
    simp only at hs hb nz first single root auto live owned hd
    simp [completed?, hs, hb, nz, first, single, root, auto, live, owned, hd]

theorem completeExtent_iff {m : Memory} {id root n : Nat} :
    m.completeExtent id = some (root, n) ↔ CompleteExtent m id root n := by
  constructor
  · intro h
    rcases hb : m.blocks[id]? with _ | (_ | b) <;> simp [completeExtent, hb] at h
    cases hp : b.position with
    | none =>
      simp [hp] at h
      obtain ⟨pos, rfl, rfl⟩ := h
      exact .direct hb hp pos
    | some pos =>
      obtain ⟨parent, offset⟩ := pos
      rcases ho : m.blocks[parent]? with _ | (_ | owner) <;> simp [hp, ho] at h
      obtain ⟨⟨rfl, size, back, top, pos⟩, rfl, rfl⟩ := h
      exact .whole hb hp size ho back top pos
  · intro h
    cases h with
    | direct hb hp pos => simp [completeExtent, hb, hp, pos]
    | whole hv hp size ho back top pos => simp [completeExtent, hv, hp, size, ho, back, top, pos]

theorem unspecifiedEq_iff {m : Memory} {a b : Addr} :
    m.unspecifiedEq a b = true ↔ UnspecifiedEquality m a b := by
  constructor
  · intro h
    unfold unspecifiedEq at h
    split at h
    · rename_i x n y k ha hb
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at h
      rcases h with ⟨ne, ⟨l, r⟩ | ⟨r, l⟩⟩
      · exact .startEnd (completeExtent_iff.mp ha) (completeExtent_iff.mp hb) ne l r
      · exact .endStart (completeExtent_iff.mp ha) (completeExtent_iff.mp hb) ne l r
    · contradiction
  · intro h
    cases h with
    | startEnd ha hb ne l r | endStart ha hb ne l r =>
      simp [unspecifiedEq, completeExtent_iff.mpr ha, completeExtent_iff.mpr hb, ne, l, r]

/-- No two views of the same allocation introduce an extra alternative. -/
theorem same_owner_fixed {m : Memory} {a b : Addr}
    (ha : CompleteExtent m a.block owner n) (hb : CompleteExtent m b.block owner k) :
    m.unspecifiedEq a b = false := by
  simp [unspecifiedEq, completeExtent_iff.mpr ha, completeExtent_iff.mpr hb]

variable {m : Memory} {a : Addr} {b : Block} {k : Nat}

/-- [dcl.init.aggr], [basic.life]/1. For an in-bounds scalar array slot
    with a tracked prefix, only the next initializer can start a lifetime.
    It changes just one cell and the length of the completed prefix. -/
theorem initItem_prefix (nz : a.block ≠ 0) (present : m.blocks[a.block]? = some (some b))
    (within : a.index < b.size) (progress : b.scalarPrefix = some k) (v : Value) :
    m.initItem a v =
      if a.index = k then
        .ok {m with
          blocks := m.blocks.setIfInBounds a.block
            (some {b with scalarPrefix := some (k+1), cells := b.cells.insert k v})}
      else .error (.unsupported "out-of-order array initialization") := by
  unfold initItem
  simp [element, storageAt, nz, present, within, progress]
  split
  · rename_i eq
    have bound := (Array.getElem?_eq_some_iff.mp present).choose
    rw [eq] at within
    rw [write]
    simp [element, storageAt, nz, bound, within, accessFault, cellPhase, eq,
      Array.setIfInBounds_setIfInBounds]
  · rfl

/-- Extending a declaration list prepends exactly the new cleanup actions. -/
theorem fieldActions_append (m : Memory) (first last : List Member) :
    m.fieldActions (first ++ last) = m.fieldActions last ++ m.fieldActions first := by
  simp [fieldActions, List.filterMap_append]

/-- A borrowed field never produces a destructor call for the referent. -/
theorem fieldActions_reference (m : Memory) (f : Member) (h : f.isRef = true) :
    m.fieldActions [f] = [] := by
  simp [fieldActions, h, guard]

/-- Allocation preserves *all* old storage, including tombstones. -/
theorem reserveLocal_preserves {m m' : Memory} {x : Param} {a : Addr}
    (h : m.reserveLocal x = .ok (m', a)) {j : Nat} (old : j < m.blocks.size) :
    m'.blocks[j]? = m.blocks[j]? := by
  by_cases limit : 2147483648 ≤ m.blocks.size
  · simp [reserveLocal, reserve, limit] at h
    contradiction
  cases hs : m.scopes <;> simp [reserveLocal, reserve, limit, Memory.name, hs] at h
  · contradiction
  cases h
  simp [Array.getElem?_push, old, Nat.ne_of_lt old]

/-- Invert a successful element lookup once for all storage updates. -/
theorem element_ok (h : m.element a = .ok b) :
    a.block ≠ 0 ∧ m.blocks[a.block]? = some (some b) ∧ a.index < b.size := by
  by_cases nz : a.block = 0
  · simp [element, storageAt, nz] at h
  rcases hb : m.blocks[a.block]? with _ | (_ | c) <;> simp [element, storageAt, nz, hb] at h
  split at h <;> cases h
  exact ⟨nz, rfl, by assumption⟩

/-- [basic.life]/1. Both explicit and vacuous initialization start the
    lifetime and preserve the frame. Only the former supplies a value. -/
theorem initScalar_effect {m m' : Memory} {a : Addr} {v : Value}
    (h : m.initScalar a v = .ok m') :
    m.phaseAt a.block = some .reserved ∧ m'.phaseAt a.block = some .live ∧
    m'.scopes = m.scopes ∧ m'.blocks.size = m.blocks.size ∧
    m'.address (.loc a) = m.address (.loc a) ∧
    m'.load (.loc a) = (match (generalizing := false) v with
      | .uninit => .error (.ub "read of indeterminate value")
      | x => .ok x) ∧
    (∀ w, m'.initScalar a w = .error (.unsupported "invalid scalar initialization")) ∧
    ∀ j, j ≠ a.block → m'.blocks[j]? = m.blocks[j]? := by
  cases he : m.element a with
  | error => simp [initScalar, he, Bind.bind, Except.bind] at h
  | ok b =>
    obtain ⟨hz, hb, _⟩ := element_ok he
    obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
    simp [initScalar, he, Bind.bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i ready
    cases h
    simp [phaseAt, address, initScalar, load, element, storageAt, accessFault, cellPhase,
      hz, get, bound, ready, Bind.bind, Except.bind, Std.TreeMap.getD_insert_self]
    exact ⟨rfl, fun _ => rfl, fun _ hj => Array.getElem?_setIfInBounds_ne (Ne.symm hj)⟩

/-- The initialized object keeps the exact slot and generation selected
    at reservation. No new allocation or second generation is needed. -/
theorem initScalar_ready {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (start : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (ready : b.phase = .reserved) (v : Value) :
    ∃ out, m.initScalar a v = .ok out ∧
      out.blocks[a.block]? = some (some {b with phase := .live, cells := b.cells.insert 0 v}) := by
  obtain ⟨bound, get⟩ := Array.getElem?_eq_some_iff.mp hb
  simp [initScalar, element, storageAt, get, nz, start, size, single, ready,
    Bind.bind, Except.bind, pure, Except.pure, bound]

/-- A retirement can only clear a previously allocated slot. It must
    clear its own slot when the fuel is positive. This holds even for
    cyclic ownership and previously cleared slots. -/
private theorem retire_slot (fuel : Nat) (bs : Array (Option Block)) (id j : Nat)
    (v : Option Block) (h : bs[j]? = some v) :
    (retire fuel bs id)[j]? = some none ∨
    (retire fuel bs id)[j]? = some v ∧ (fuel = 0 ∨ id ≠ j) := by
  induction fuel generalizing bs id v with
  | zero => exact .inr ⟨h, .inl rfl⟩
  | succ fuel ih =>
    rw [retire]
    split
    · right; exact ⟨h, .inr (by rintro rfl; grind)⟩
    · by_cases eq : id = j
      · subst id; exact .inl (by assumption)
      · exact .inr ⟨h, .inr eq⟩
    · rename_i owner _
      let P := fun xs : Array (Option Block) =>
        xs[j]? = some none ∨ xs[j]? = some v ∧ (fuel + 1 = 0 ∨ id ≠ j)
      have descend (xs : Array (Option Block)) (i : Nat) (hx : P xs) : P (retire fuel xs i) := by
        rcases hx with dead | ⟨live,other⟩
        · exact .inl ((ih xs i _ dead).elim (fun h => h) And.left)
        · exact (ih xs i _ live).imp_right fun h => ⟨h.1,other⟩
      have first : P (bs.setIfInBounds id none) := by
        by_cases eq : id = j
        · subst id; exact .inl (by simp [(Array.getElem?_eq_some_iff.mp h).choose])
        exact .inr ⟨(Array.getElem?_setIfInBounds_ne eq).trans h, .inr eq⟩
      refine List.foldlRecOn (motive := P) owner.fields _ ?_ ?_
      · refine Array.foldl_induction (fun _ xs => P xs) ?_ (fun _ xs hx => descend xs _ hx)
        cases owner.whole with
        | none => exact first
        | some a =>
          by_cases eq : a.block = j
          · exact .inl (by simp [eq, (Array.getElem?_eq_some_iff.mp h).choose])
          unfold P at *
          simpa only [Array.getElem?_setIfInBounds_ne eq] using first
      · intro xs hx f _
        cases f.binding with
        | none => exact hx
        | some a =>
          by_cases ref : f.isRef
          · simpa [ref] using hx
          · simpa [ref] using descend xs a.block hx

theorem retire_preserves_tombstone (fuel : Nat) (bs : Array (Option Block))
    (id dead : Nat) (h : bs[dead]? = some none) :
    (retire fuel bs id)[dead]? = some none :=
  (retire_slot fuel bs id dead _ h).elim (fun h => h) And.left

theorem retire_self {bs : Array (Option Block)} {j : Nat} (within : j < bs.size) :
    (retire bs.size bs j)[j]? = some none :=
  (retire_slot bs.size bs j j _ (Array.getElem?_eq_getElem within)).resolve_right
    (fun h => h.2.elim (Nat.ne_of_gt (Nat.zero_lt_of_lt within)) (· rfl))

/-- Ending an allocated record marks the block as ended, including when
    an earlier cleanup has already retired the same block. -/
theorem endRecord_tombstone (m : Memory) (a : Addr) (within : a.block < m.blocks.size) :
    (m.endRecord (.loc a)).blocks[a.block]? = some none := retire_self within

/-- [expr.new]/25. Exiting with a provisional dynamic array always
    retires it, even when newer temporaries precede it in the scope.
    No assumption about the number of initialized elements is needed. -/
theorem leave_dynamic_array {m : Memory} {s : Scope} {rest : List Scope} {id : Nat} {b : Block}
    (hs : m.scopes = s :: rest) (owner : id ∈ s.owned)
    (present : m.blocks[id]? = some (some b)) (dyn : b.storage = .dynamic true) :
    m.leave.blocks[id]? = some none := by
  let step (mem : Memory) (i : Nat) :=
    match mem.blocks[i]? with
    | some (some {storage := .member, ..}) => mem
    | _ => mem.expire i
  let dead := fun mem : Memory => mem.blocks[id]? = some none
  have stays (mem : Memory) (i : Nat) (h : dead mem) : dead (step mem i) := by
    unfold step
    split
    · exact h
    · exact retire_preserves_tombstone _ _ _ _ h
  suffices ∀ ids : List Nat, ∀ mem : Memory,
      (mem.blocks[id]? = some (some b) ∧ id ∈ ids) ∨ dead mem →
      dead (ids.foldl step mem) by
    rw [leave, hs]
    exact this s.owned {m with scopes := rest} (.inl ⟨present, owner⟩)
  intro ids
  induction ids with
  | nil =>
    intro mem h
    simpa using h
  | cons i ids ih =>
    intro mem h
    apply ih
    rcases h with ⟨alive, owns⟩ | past
    · rcases List.mem_cons.mp owns with rfl | later
      · right
        have bound := (Array.getElem?_eq_some_iff.mp alive).choose
        have same : step mem id = mem.expire id := by
          unfold step
          rw [alive]
          split
          · rename_i bad
            cases bad
            contradiction
          · rfl
        rw [same]
        exact retire_self bound
      · unfold step
        split
        · exact .inl ⟨alive, later⟩
        · rcases retire_slot mem.blocks.size mem.blocks i id _ alive with gone | ⟨now,_⟩
          · exact .inr gone
          · exact .inl ⟨now, later⟩
    · exact .inr (stays mem i past)

end Theseus.Memory
