import Theseus.ClassPlacement
import Theseus.ClassLifetime

namespace Theseus

open Memory

/-- Equal bindings induce the same successors under either policy, even
    when the target is invalid. In the success case both continuations
    carry the same owner key, independent of the spelling of the alias. -/
theorem Step.placeClass_alias_iff {m : Memory} {id alias : String}
    (same : m.lookup id = m.lookup alias) :
    Step p mode (.live (.eval (.placeClass i id name e) :: k) vs m) t ↔
    Step p mode (.live (.eval (.placeClass i alias name e) :: k) vs m) t := by
  have eq : ClassPlacement p i m id name e k vs t ↔
      ClassPlacement p i m alias name e k vs t := by
    rw [classPlacement_iff, classPlacement_iff]
    simp only [classPlacement, selectClass, classTarget_alias same, nestedTarget?, localOwner_alias same]
  constructor
  · intro h; cases h with | placeClass step => exact .placeClass (eq.mp step)
  · intro h; cases h with | placeClass step => exact .placeClass (eq.mpr step)

theorem Step.endClass_alias_iff {m : Memory} {id alias : String}
    (same : m.lookup id = m.lookup alias) :
    Step p mode (.live (.eval (.endClass i id name) :: k) vs m) t ↔
    Step p mode (.live (.eval (.endClass i alias name) :: k) vs m) t := by
  have eq : ClassSelection p i m id name (ExplicitDestruction p i m k vs) t ↔
      ClassSelection p i m alias name (ExplicitDestruction p i m k vs) t := by
    rw [endClass_iff, endClass_iff]
    simp only [selectClass, classTarget_alias same, nestedTarget?, localOwner_alias same]
  constructor
  · intro h; cases h with | endClass step => exact .endClass (eq.mp step)
  · intro h; cases h with | endClass step => exact .endClass (eq.mpr step)

/-- Changing lifetime phase preserves every name designating this slot.
    No lvalue-to-rvalue conversion or live access is needed for selection. -/
theorem Memory.ClassTransition.target {m out : Memory} {id name : String}
    (h : ClassTransition m key op (.ok out)) (target : ClassTarget p m id name key) :
    ClassTarget p out id name key := by
  cases target with
  | bound hx slot => exact .bound ((h.frame.2.2.1 id).trans hx) (h.slot slot)

/-- [basic.life]/8. After a failed replacement, a still-bound second
    reference can reserve a fresh generation of the original owner.
    All aliases of that owner remain usable for *selection*. Ordinary
    access to the reserved generation is governed by ClassTransition.gap. -/
theorem class_retry_alias {m dead : Memory} {key : ClassKey} {id : String}
    (target : ClassTarget p m id key.name key)
    (root : m.blocks[key.addr.block]? = some (some b))
    (failed : ClassTransition m key (.retire loc) (.ok dead))
    (mode : Policy) (i : Info) (e : Expr) (k : Code) (vs : Stack) :
    ∃ again next, again.blocks[key.addr.block]? = some (some next) ∧
      next.phase = .reserved ∧ next.generation = b.generation + 1 ∧ next.owedAt = none ∧
      again.scopes = m.scopes ∧
      ∀ alias, m.lookup alias = m.lookup id →
        Step p mode (.live (.eval (.placeClass i alias key.name e) :: k) vs dead)
          (.live (.eval e :: .commitClass i key :: k) vs again) ∧
        ClassTarget p again alias key.name key := by
  cases target with
  | bound bound slot =>
    obtain ⟨_, again, next, _, _, _, _, retry, _, atNext, phase, gen, owed, scopes, _⟩ :=
      failed.retry slot root
    refine ⟨again, next, atNext, phase, gen, owed, scopes, ?_⟩
    intro alias same
    have before : ClassTarget p m alias key.name key := .bound (same.trans bound) slot
    have selected := failed.target before
    exact ⟨.placeClass (.found selected (.changed (failed.slot slot) retry)), retry.target selected⟩

/-- Two aliases cannot reserve a slot twice during argument evaluation.
    As for scalar placement, reentrant reuse is outside the fragment. -/
theorem class_pending_alias {m : Memory} {key : ClassKey} {id : String}
    (target : ClassTarget p m id key.name key)
    (root : m.blocks[key.addr.block]? = some (some b)) (reserved : b.phase = .reserved)
    (mode : Policy) (i : Info) (e : Expr) (k : Code) (vs : Stack) :
    Step p mode (.live (.eval (.placeClass i id key.name e) :: k) vs m)
      (checked i (.error (.unsupported "invalid class lifetime transition"))) := by
  have reject : ClassTransition m key .reserve
      (.error (.unsupported "invalid class lifetime transition")) := by
    apply ClassTransition.invalid
    intro other lookup allowed
    rw [root] at lookup
    cases lookup
    have impossible := classAllowed_iff.mp allowed
    simp [reserved, classAllowed] at impossible
  have selected := target
  cases target with
  | bound _ slot => exact .placeClass (.found selected (.failed slot reject))

/-- A reference-only scope neither owns the complete object nor schedules
    its destructor. Dropping this scope preserves the canonical slot at any
    phase, including after failure and before a handler retries. -/
theorem Memory.ClassSlot.leave_reference {m : Memory} {id name alias : String} {a : Addr}
    (slot : ClassSlot p m id name key)
    (scope : m.scopes = { names := [(alias, a)] } :: outer) (distinct : id ≠ alias) :
    ClassSlot p m.leave id name key ∧ m.leave.blocks = m.blocks ∧
      m.leave.scopes = outer ∧ m.leave.scheduled key.addr key.dtor = true := by
  have blocks : m.leave.blocks = m.blocks := by simp [leave, scope]
  have scopes : m.leave.scopes = outer := by simp [leave, scope]
  cases slot with
  | @localSlot addr b r lookup block record runtime nz ix kind own ty len elems pos arr pref flat due =>
    have exit : m.leave.scheduled addr (r.dtor.getD "") = true := by
      simpa [scheduled, scopes, scope] using due
    refine ⟨.localSlot ?_ (blocks ▸ block) record ?_ nz ix kind own ty len elems pos arr pref ?_ exit,
      blocks, scopes, exit⟩
    · simpa [Memory.lookup, scopes, scope, distinct, Ne.symm distinct] using lookup
    · simpa [inConstant, constantFloor, scope, scopes] using runtime
    · simpa only [flatFields, blocks] using flat

/-- Unlike a second reservation through a synonym, a nested operation
    on a distinct complete object retains the enclosing destination, its
    phase and field state. No disjoint-member hypothesis is necessary. -/
theorem Memory.ClassTransition.other_target {m out : Memory} {key other : ClassKey}
    {id name id' name' : String}
    (h : ClassTransition m key op (.ok out)) (target : ClassTarget p m id name key)
    (peer : ClassTarget p m id' name' other) (ne : other.addr.block ≠ key.addr.block) :
    ClassTarget p out id' name' other ∧
      out.blocks[other.addr.block]? = m.blocks[other.addr.block]? ∧
      ∀ b j, m.blocks[other.addr.block]? = some (some b) → ownsField b j = true →
        out.blocks[j]? = m.blocks[j]? := by
  cases target with
  | bound _ slot =>
    cases peer with
    | bound lookup old =>
      refine ⟨.bound ((h.frame.2.2.1 id').trans lookup) (h.other_slot slot old ne), ?_,
        fun _ _ hb owns => h.other_class slot old ne hb (.inr owns)⟩
      have root : ∃ b, m.blocks[other.addr.block]? = some (some b) := by
        generalize eq : other.id = owner at old
        cases old with
        | localSlot _ hb => exact ⟨_, hb⟩
      obtain ⟨_, hb⟩ := root
      exact h.other_class slot old ne hb (.inl rfl)

end Theseus
