import Theseus.ClassShape

namespace Theseus.Memory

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

/-- No block can be reached along two different ordinary field paths. -/
theorem NestedFields.nodup (shape : NestedFields m p a b r ids) : ids.Nodup := by
  cases shape
  assumption

private theorem ChildSlot.canonical (edge : ChildSlot m a f t x c) :
    ChildSlot m a f t ⟨x.block, 0⟩ c := by
  rw [← edge.start]
  exact edge

private theorem recordShape_descendant (shape : RecordShape m p fuel a b r ids) (mem : j ∈ ids) :
    ∃ parent f t c, a.block ≤ parent.block ∧ ChildSlot m parent f t ⟨j, 0⟩ c := by
  induction fuel generalizing a b r ids with
  | zero => cases shape
  | succ n ih =>
    obtain ⟨_, _, _, _, members⟩ := shape
    generalize b.fields = fs, r.fields = ts at members
    induction members with
    | nil => contradiction
    | cons head _ tail =>
      rcases List.mem_append.mp mem with here | later
      · cases head with
        | reference => contradiction
        | scalar _ _ edge _ _ _ =>
          obtain rfl := List.mem_singleton.mp here
          exact ⟨_, _, _, _, Nat.le_refl _, edge.canonical⟩
        | record _ _ edge _ _ _ sub =>
          rcases List.mem_cons.mp here with rfl | inside
          · exact ⟨_, _, _, _, Nat.le_refl _, edge.canonical⟩
          · obtain ⟨parent, f, t, c, ge, child⟩ := ih sub inside
            exact ⟨parent, f, t, c, Nat.le_trans (Nat.le_of_lt edge.later) ge, child⟩
      · exact tail later

/-- Every entry is backed by a checked member block at the indicated
    coordinate. A reference binding alone cannot justify an entry. -/
theorem NestedFields.descendant (shape : NestedFields m p a b r ids) (mem : j ∈ ids) :
    ∃ parent f t c, a.block ≤ parent.block ∧ ChildSlot m parent f t ⟨j, 0⟩ c := by
  cases shape with
  | checked _ tree _ => exact recordShape_descendant tree mem

theorem NestedFields.later (shape : NestedFields m p a b r ids) (mem : j ∈ ids) :
    a.block < j := by
  obtain ⟨_, _, _, _, ge, edge⟩ := shape.descendant mem
  exact Nat.lt_of_le_of_lt ge edge.later

theorem NestedFields.not_mem (shape : NestedFields m p a b r ids) : a.block ∉ ids :=
  fun mem => (Nat.lt_irrefl _) (shape.later mem)

private theorem MembersShape.covers (shape : MembersShape m p a sub fs ts ids)
    (mem : f ∈ fs) (ref : f.isRef = false) (binding : f.binding = some x) : x.block ∈ ids := by
  induction shape with
  | nil => contradiction
  | cons head _ tail =>
    rcases List.mem_cons.mp mem with rfl | later
    · apply List.mem_append_left
      cases head with
      | reference _ yes _ => simp [yes] at ref
      | scalar _ _ edge _ _ _ | record _ _ edge _ _ _ _ =>
        cases Option.some.inj (edge.binding.symm.trans binding)
        exact List.mem_cons_self
    · exact List.mem_append_right _ (tail later)

/-- In particular the complete direct ordinary footprint is included. -/
theorem NestedFields.covers (shape : NestedFields m p a b r ids)
    (owns : ownsField b j = true) : j ∈ ids := by
  obtain ⟨_, ⟨_, _, _, _, fields⟩, _⟩ := shape
  simp only [ownsField, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Option.any_eq_true, beq_iff_eq] at owns
  obtain ⟨f, mem, ref, x, binding, rfl⟩ := owns
  exact fields.covers mem ref binding

end Theseus.Memory
