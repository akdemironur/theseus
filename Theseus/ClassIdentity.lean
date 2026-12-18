import Theseus.ClassStorage

namespace Theseus.Memory

/-- Successful edits preserve every surrounding binding and implicit
    destructor registration, including its position in the owning scope.
    In particular no replacement consumes another storage coordinate. -/
theorem ClassTransition.frame {m out : Memory}
    (h : ClassTransition m key op (.ok out)) :
    out.blocks.size = m.blocks.size ∧ out.scopes = m.scopes ∧
    (∀ id, out.lookup id = m.lookup id) ∧
    ∀ a d, out.scheduled a d = m.scheduled a d := by
  cases h with
  | change hb _ image =>
    refine ⟨?_, image.scopes, fun id => by simp [lookup, image.scopes],
      fun a d => by simp [scheduled, image.scopes]⟩
    rw [← (classImage_iff hb).mp image]
    simp [editClass]

theorem ClassTransition.image {m out : Memory} {key : ClassKey}
    (h : ClassTransition m key op (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b)) :
    ClassImage m out key b op := by
  cases h with
  | change hb _ image => rw [root] at hb; cases hb; exact image

/-- Rebinding a reference member never changes the set of blocks the
    class owns. In particular a referent outside this set is not retired. -/
theorem ownsField_classRoot (key : ClassKey) (b : Block) (op : ClassAction) (j : Nat) :
    ownsField (classRoot key b op) j = ownsField b j := by
  cases op <;> try rfl
  unfold ownsField
  simp only [classRoot, List.any_map]
  congr 1
  funext f
  cases h : f.isRef <;> simp [h]

/-- [basic.life]/8. Only a reservation creates a distinct identity.
    The containing block and each ordinary member advance together. -/
theorem ClassTransition.generations {m out : Memory} {key : ClassKey}
    (h : ClassTransition m key op (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b)) :
    ∃ next, out.blocks[key.addr.block]? = some (some next) ∧
      next.generation = (if op = .reserve then b.generation + 1 else b.generation) ∧
      next.storage = b.storage ∧ next.localDecl = b.localDecl ∧ next.ty = b.ty ∧
      next.recordBytes = b.recordBytes ∧
      (∀ f ∈ b.fields, f.isRef = false → f ∈ next.fields) ∧
      (∀ j, ownsField next j = ownsField b j) ∧
      ∀ j c, j ≠ key.addr.block → ownsField b j = true → m.blocks[j]? = some (some c) →
        ∃ d, out.blocks[j]? = some (some d) ∧
          d.generation = (if op = .reserve then c.generation + 1 else c.generation) ∧
          d.storage = c.storage ∧ d.position = c.position ∧ d.ty = c.ty := by
  have image := h.image root
  refine ⟨_, image.root, ?_, ?_, ?_, ?_, ?_, ?_, ownsField_classRoot key b op, ?_⟩
  all_goals try (cases op <;> rfl)
  · intro f mem ref
    cases op <;> try exact mem
    exact List.mem_map.mpr ⟨f, mem, by simp [ref]⟩
  intro j c ne owns present
  refine ⟨classField op c, by simp [image.members j ne owns, present], ?_, ?_, ?_, ?_⟩
  all_goals cases op <;> rfl

/-- Reservation clears a reference binding, keeping ordinary field
    coordinates. The referenced block itself is unchanged whenever it is
    distinct from the owner and every one of its ordinary members. -/
theorem ClassTransition.clear_reference {m out : Memory} {key : ClassKey} {f : Member}
    (h : ClassTransition m key .reserve (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b))
    (mem : f ∈ b.fields) (ref : f.isRef = true) :
    ∃ next, out.blocks[key.addr.block]? = some (some next) ∧
      {f with binding := none} ∈ next.fields ∧
      ∀ a, f.binding = some a → a.block ≠ key.addr.block → ownsField b a.block = false →
        out.blocks[a.block]? = m.blocks[a.block]? := by
  have image := h.image root
  refine ⟨_, image.root, ?_, fun _ _ ne ext => image.other _ ne ext⟩
  exact List.mem_map.mpr ⟨f, mem, by simp [ref]⟩

private def updatedMember (op : ClassAction) (f : Member) : Member :=
  match op with
  | .reserve => if f.isRef then {f with binding := none} else f
  | _ => f

private theorem classRoot_fields (key : ClassKey) (b : Block) (op : ClassAction) :
    (classRoot key b op).fields = b.fields.map (updatedMember op) := by
  cases op
  · rfl
  all_goals exact (List.map_id b.fields).symm

private theorem flatFields_after {m out : Memory} {key : ClassKey}
    (image : ClassImage m out key b op) (flat : flatFields m key.addr b r = true) :
    flatFields out key.addr (classRoot key b op) r = true := by
  simp only [flatFields, classRoot_fields, List.length_map, List.zip_map_left, List.all_map,
    Bool.and_eq_true, List.all_eq_true] at flat ⊢
  refine ⟨flat.1, ?_⟩
  rintro ⟨f, t⟩ mem
  have prev := flat.2 (f, t) mem
  cases ref : f.isRef with
  | true =>
    cases op <;> simpa [updatedMember, ref, Function.comp_def, Prod.map] using prev
  | false =>
    have keep : updatedMember op f = f := by cases op <;> simp [updatedMember, ref]
    simp only [Function.comp_apply, Prod.map, id_eq, keep]
    cases bound : f.binding with
    | none => simp [ref, bound] at prev
    | some x =>
      simp [ref, bound, Option.any_eq_true, Option.join_eq_some_iff] at prev ⊢
      obtain ⟨types, ⟨⟨zero, nz⟩, ne⟩, c, hb, props⟩ := prev
      have owns : ownsField b x.block = true :=
        List.any_eq_true.mpr ⟨f, (List.of_mem_zip mem).1, by simp [ref, bound]⟩
      refine ⟨types, ⟨⟨zero, nz⟩, ne⟩, classField op c, ?_, ?_⟩
      · simp [image.members _ ne owns, hb]
      · cases op <;> exact props

/-- [basic.life]/5,8–9. Each transition preserves the original class slot,
    even when it has no live object. A retry or a destructor still checks
    the very same owner, class type, flat layout and scheduled action. -/
theorem ClassTransition.slot {m out : Memory} {id name : String}
    (h : ClassTransition m key op (.ok out)) (slot : ClassSlot p m id name key) :
    ClassSlot p out id name key := by
  cases slot with
  | @localSlot a b r hx hb hr rt nz ix kind own ty len elems pos arr pref flat due =>
    have image := h.image hb
    obtain ⟨_, scopes, lookup, scheduled⟩ := h.frame
    refine .localSlot ((lookup id).trans hx) image.root hr ?_ nz ix ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (flatFields_after image flat) ((scheduled _ _).trans due)
    · simpa [inConstant, constantFloor, scopes] using rt
    all_goals cases op <;> assumption

private theorem ordinary_block {m : Memory} {a : Addr}
    (flat : flatFields m a b r = true) (owns : ownsField b j = true) :
    j ≠ 0 ∧ j ≠ a.block ∧ ∃ c, m.blocks[j]? = some (some c) ∧
      c.size = 1 ∧ c.scalarPrefix = none ∧ c.arraySite = none := by
  simp only [ownsField, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Option.any_eq_true, beq_iff_eq] at owns
  obtain ⟨f, mem, ref, x, binding, rfl⟩ := owns
  simp only [flatFields, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at flat
  have pair : f ∈ (b.fields.zip r.fields).map Prod.fst := by
    rwa [List.map_fst_zip (Nat.le_of_eq flat.1.2)]
  obtain ⟨⟨g, t⟩, there, rfl⟩ := List.mem_map.mp pair
  change g.isRef = false at ref
  change g.binding = some x at binding
  have props := flat.2 (g, t) there
  simp [ref, binding, Option.any_eq_true, Option.join_eq_some_iff] at props
  obtain ⟨_, ⟨⟨_, nz⟩, ne⟩, c, hb, ⟨⟨⟨⟨⟨⟨_, len⟩, _⟩, pref⟩, _⟩, arr⟩, _⟩⟩ := props
  exact ⟨nz, ne, c, hb, len, pref, arr⟩

/-- [basic.life]/6–7. In retained storage the address can still be
    formed, but the former value cannot be read or assigned. -/
def InactiveStorage (m : Memory) (a : Addr) : Prop :=
  m.address (.loc a) = .ok (.ptr a) ∧
  m.load (.loc a) = .error (.ub "object outside its lifetime") ∧
  ∀ v, m.write (.loc a) v = .error (.ub "object outside its lifetime")

private theorem inactive_storage {m : Memory} {a : Addr} {b : Block}
    (hb : m.blocks[a.block]? = some (some b)) (nz : a.block ≠ 0)
    (start : a.index = 0) (size : b.size = 1) (single : b.scalarPrefix = none)
    (direct : b.arraySite = none) (inactive : b.phase ≠ .live) :
    InactiveStorage m a := by
  have h := inactive_scalar hb nz start size single direct inactive
  exact ⟨(h .unit).1, (h .unit).2.1, fun v => (h v).2.2⟩

/-- The gap includes *all* ordinary members, even those previously
    initialized by a constructor that ultimately threw. Neither a saved
    field pointer nor a fresh selection through the receiver allows access. -/
theorem ClassTransition.gap {m out : Memory} {key : ClassKey} {id name : String}
    (h : ClassTransition m key op (.ok out)) (slot : ClassSlot p m id name key)
    (closed : op = .reserve ∨ ∃ loc, op = .retire loc) :
    InactiveStorage out key.addr ∧
    (∀ field, out.member (.loc key.addr) field = .error (.ub "object outside its lifetime")) ∧
    out.beginDestruction (.loc key.addr) = .error (.ub "destruction outside its lifetime") ∧
    ∀ b j, m.blocks[key.addr.block]? = some (some b) → ownsField b j = true →
      InactiveStorage out ⟨j, 0⟩ := by
  cases slot with
  | @localSlot a b r _ hb _ _ nz ix _ _ _ len _ _ arr pref flat _ =>
    have image := h.image hb
    have deny : ∀ field, out.member (.loc a) field = .error (.ub "object outside its lifetime") ∧
        out.beginDestruction (.loc a) = .error (.ub "destruction outside its lifetime") := by
      rcases closed with rfl | ⟨_, rfl⟩
      · exact reserved_inaccessible image.root rfl nz ix (by change 0 < b.size; omega)
      · exact ended_inaccessible image.root rfl nz ix (by change 0 < b.size; omega)
    refine ⟨?_, fun field => (deny field).1, (deny "").2, ?_⟩
    · rcases closed with rfl | ⟨_, rfl⟩ <;>
        exact inactive_storage image.root nz ix len pref arr (by simp [classRoot])
    · intro c j root owns
      change m.blocks[a.block]? = some (some c) at root
      rw [hb] at root
      cases root
      obtain ⟨nonzero, ne, field, present, size, single, direct⟩ := ordinary_block flat owns
      have next : out.blocks[j]? = some (some (classField op field)) := by
        simp [image.members j ne owns, present]
      rcases closed with rfl | ⟨_, rfl⟩ <;>
        exact inactive_storage next nonzero rfl size single direct (by simp [classField])

/-- Successful construction publishes the owner without rewriting any
    member state or creating a second identity. -/
theorem ClassTransition.publish {m out : Memory} {key : ClassKey}
    (h : ClassTransition m key .publish (.ok out))
    (root : m.blocks[key.addr.block]? = some (some b)) :
    b.phase = .constructing ∧
    out.blocks[key.addr.block]? = some (some { b with phase := .live }) ∧
    ∀ j, j ≠ key.addr.block → out.blocks[j]? = m.blocks[j]? := by
  cases h with
  | change hb allowed image =>
    rw [root] at hb
    cases hb
    have complete : ∀ phase, AllowedClassAction phase .publish → phase = .constructing := by
      intro phase action
      cases action
      rfl
    refine ⟨complete _ allowed, image.root, ?_⟩
    intro j ne
    cases owns : ownsField b j with
    | false => exact image.other j ne owns
    | true =>
      rw [image.members j ne owns]
      rcases m.blocks[j]? with _ | (_ | _) <;> rfl

/-- [basic.life]/5,8–9. After a failed argument, a failed constructor or
    a completed explicit destructor, reserving the same slot again is
    possible. The retry clears the outstanding failure location and starts
    exactly one new generation, including for every ordinary member. -/
theorem ClassTransition.retry {m dead : Memory} {key : ClassKey} {id name : String}
    (h : ClassTransition m key (.retire loc) (.ok dead))
    (slot : ClassSlot p m id name key)
    (root : m.blocks[key.addr.block]? = some (some b)) :
    ∃ ended again next, dead.blocks[key.addr.block]? = some (some ended) ∧
      ended.phase = .ended ∧ ended.generation = b.generation ∧
      ended.owedAt = (if key.dtor.isEmpty then none else some loc) ∧
      ClassTransition dead key .reserve (.ok again) ∧ ClassSlot p again id name key ∧
      again.blocks[key.addr.block]? = some (some next) ∧ next.phase = .reserved ∧
      next.generation = b.generation + 1 ∧ next.owedAt = none ∧ again.scopes = m.scopes ∧
      (∀ j, j ≠ key.addr.block → ownsField b j = false → again.blocks[j]? = m.blocks[j]?) ∧
      ∀ j c, j ≠ key.addr.block → ownsField b j = true → m.blocks[j]? = some (some c) →
        ∃ d, again.blocks[j]? = some (some d) ∧ d.phase = .reserved ∧
          d.generation = c.generation + 1 ∧ d.cells = ∅ ∧ d.fill = .uninit := by
  have before := h.image root
  let ended := classRoot key b (.retire loc)
  let again := dead.editClass key ended .reserve
  have after : ClassImage dead again key ended .reserve := (classImage_iff before.root).mpr rfl
  have retry : ClassTransition dead key .reserve (.ok again) := .change before.root .retry after
  refine ⟨ended, again, _, before.root, rfl, rfl, rfl, retry, retry.slot (h.slot slot),
    after.root, rfl, rfl, rfl, after.scopes.trans before.scopes, ?_, ?_⟩
  · intro j ne ext
    exact (after.other j ne ext).trans (before.other j ne ext)
  · intro j c ne owns present
    refine ⟨classField .reserve (classField (.retire loc) c), ?_, rfl, rfl, rfl, rfl⟩
    rw [after.members j ne owns, before.members j ne owns, present]
    rfl

end Theseus.Memory
