import Theseus.Cleanup
import Theseus.ControlSteps

namespace Theseus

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
