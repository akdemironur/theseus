import Theseus.Control

namespace Theseus

/-- [class.temporary]/6–7, [except.ctor]/2–3. The array owns the
    completed prefix. The two independent lists track storage retirement
    and destructor calls. The root is absent for new[] and class fields. -/
inductive Rollback : Option Nat → Memory → Memory → Prop where
  | unchanged : Rollback none m m
  | empty : Rollback (some rootId) ⟨bs, []⟩ ⟨bs, []⟩
  | ordered {s : Scope} :
      GuardOrder (· == rootId) s.extended.contains s.owned owners →
      GuardOrder (Memory.selectedCleanup (· == rootId))
        (Memory.selectedCleanup s.extended.contains) s.exits actions →
      Rollback (some rootId) ⟨bs, s :: rest⟩
        ⟨bs, {s with owned := owners, exits := actions} :: rest⟩

theorem rollback_iff : Rollback root m out ↔ m.orderRollback root = out := by
  constructor
  · intro h
    cases h with
    | unchanged => simp [Memory.orderRollback]
    | empty => rfl
    | ordered owners actions =>
      simp [Memory.orderRollback, guardOrder_iff.mp owners, guardOrder_iff.mp actions]
  · rintro rfl
    rcases m with ⟨bs, ss⟩
    cases root with
    | none => exact .unchanged
    | some rootId =>
      cases ss with
      | nil => exact .empty
      | cons => exact .ordered (guardOrder_iff.mpr rfl) (guardOrder_iff.mpr rfl)

/-- A change of order has no effect on blocks or bindings. Exactly
    the same ownership and cleanup obligations remain in the same scope. -/
theorem Rollback.preserves {m out : Memory} (h : Rollback root m out) :
    out.blocks = m.blocks ∧ ∀ s rest, m.scopes = s :: rest →
      ∃ owners actions, List.Perm owners s.owned ∧ List.Perm actions s.exits ∧
        out.scopes = {s with owned := owners, exits := actions} :: rest := by
  cases h with
  | unchanged =>
    exact ⟨rfl, fun s rest hs => ⟨_, _, .refl _, .refl _, hs⟩⟩
  | empty => exact ⟨rfl, by simp⟩
  | ordered ho ha =>
    refine ⟨rfl, ?_⟩
    intro s rest hs
    cases hs
    exact ⟨_, _, ho.perm, ha.perm, rfl⟩

/-- Storage-only entries have no destructor. If filtering owners into
    cleanup actions gave the original schedule and includes the array,
    the same projection gives the new schedule after reordering. -/
theorem Rollback.aligned {s : Scope} {out : Memory}
    (h : Rollback (some rootId) ⟨bs, s :: rest⟩ out)
    (action : Nat → Option (String × Value))
    (based : ∀ x y, action x = some y → y.2 = .loc ⟨x, 0⟩)
    (scheduled : (action rootId).isSome = true)
    (aligned : s.exits = s.owned.filterMap action) :
    ∃ t, out.scopes = t :: rest ∧ t.exits = t.owned.filterMap action := by
  cases h with
  | ordered owners actions =>
    have projects (select : Nat → Bool) (x : Nat) (y : String × Value)
        (hx : action x = some y) : Memory.selectedCleanup select y = select x := by
      rcases y with ⟨fn, v⟩
      have eq : v = .loc ⟨x, 0⟩ := based _ _ hx
      subst v
      rfl
    refine ⟨_, rfl, ?_⟩
    simp only [← guardOrder_iff.mp actions, ← guardOrder_iff.mp owners, aligned]
    symm
    apply orderGuard_filterMap action s.owned (projects _) (projects _)
    intro x hx
    have eq : x = rootId := by simpa using hx
    exact eq.symm ▸ scheduled

/-- No change in cleanup order is permitted before a successful
    attachment. A failure to attach propagates the primitive fault. -/
inductive ElementAttachment (i : Info) (arr : Value) (k : Code) (m : Memory) :
    Stack → State → Prop where
  | empty : ElementAttachment i arr k m []
      (checked i (.error (.unsupported "empty operand stack")))
  | error : m.recordElement arr v = .error f →
      ElementAttachment i arr k m (v :: vs) (checked i (.error f))
  | attach {mid : Memory} : m.recordElement arr v = .ok mid →
      Rollback (mid.rollbackTarget arr) mid out →
      ElementAttachment i arr k m (v :: vs) (.live k vs out)

theorem elementAttachment_iff :
    ElementAttachment i arr k m vs out ↔ attachElement i arr k vs m = out := by
  constructor
  · intro h
    cases h with
    | empty => rfl
    | error he =>
      simp only [attachElement, pop, Memory.attachElement, he, Bind.bind, Except.bind]
    | attach he order =>
      simp only [attachElement, pop, Memory.attachElement, he, Bind.bind, Except.bind,
        pure, Except.pure, rollback_iff.mp order]
      rfl
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons v vs =>
      simp only [attachElement, pop, Memory.attachElement, Bind.bind, Except.bind]
      cases he : m.recordElement arr v with
      | error => exact .error he
      | ok => exact .attach he (rollback_iff.mpr rfl)

/-- The inductive transition inherits the exact prefix cleanup theorem.
    A malformed attachment cannot reach this live continuation. -/
theorem ElementAttachment.cleanup {m out : Memory} {parent a : Addr} {b child : Block}
    {xs : Array Addr} (owner : m.blocks[parent.block]? = some (some b))
    (phase : b.phase = .constructing) (items : b.elements = some xs)
    (present : m.blocks[a.block]? = some (some child))
    (apart : ∀ x ∈ xs.toList, x.block ≠ a.block ∧ x.block ≠ parent.block)
    (h : ElementAttachment i (.loc parent) k m (.loc a :: vs) (.live k vs out)) :
    ∃ fn, out.memberActions (.loc parent) = (fn, .loc a) :: m.memberActions (.loc parent) := by
  apply Memory.attachElement_cleanup owner phase items present apart
  have live := elementAttachment_iff.mp h
  cases he : m.attachElement (.loc parent) (.loc a) with
  | error f =>
    cases f <;> simp [attachElement, pop, he, Bind.bind, Except.bind, checked, invalid] at live
  | ok result =>
    simp [attachElement, pop, he, Bind.bind, Except.bind, checked, pure, Except.pure] at live
    rw [live]

end Theseus
