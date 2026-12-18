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

end Theseus
