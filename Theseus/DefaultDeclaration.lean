import Theseus.Initialization
import Theseus.ControlSteps

namespace Theseus

theorem localScalarArray_iff :
    localScalarArray ty = some (t, n) ↔
    ty = .array t n ∧ Memory.scalarElement t = true ∧ 0 < n := by
  cases ty <;> simp [localScalarArray]
  grind

theorem defaultDeclaration_iff : DefaultDeclaration i x k vs m s ↔ uninitialized i x k vs m = s := by
  constructor
  · intro h
    cases h with
    | reference hr => simp [uninitialized, hr]
    | scalar hr ht hs | scalarError hr ht hs => simp [uninitialized, hr, ht, hs]
    | array hr ht scalar pos hs | arrayError hr ht scalar pos hs =>
      have arr := localScalarArray_iff.mpr ⟨ht, scalar, pos⟩
      have composite : Memory.scalarElement x.ty = false := by rw [ht]; rfl
      simp [uninitialized, hr, composite, arr, hs]
    | invalid hr ht no =>
      have missing : localScalarArray x.ty = none := by
        rcases he : localScalarArray x.ty with _ | ⟨t, n⟩
        · rfl
        obtain ⟨eq, valid, pos⟩ := localScalarArray_iff.mp he
        exact (no t n eq valid pos).elim
      simp [uninitialized, hr, ht, missing]
  · rintro rfl
    cases hr : x.isRef with
    | true =>
      simp only [uninitialized, hr, ite_true]
      exact .reference hr
    | false =>
      simp only [uninitialized, hr, Bool.false_eq_true, ite_false]
      cases ht : Memory.scalarElement x.ty with
      | true =>
        rcases hs : m.reserveLocal x with f | ⟨mid, a⟩
        · exact .scalarError hr ht hs
        · exact .scalar hr ht hs
      | false =>
        rcases he : localScalarArray x.ty with _ | ⟨t, n⟩
        · refine .invalid hr ht ?_
          intro t n eq scalar pos
          have := localScalarArray_iff.mpr ⟨eq, scalar, pos⟩
          rw [he] at this
          contradiction
        obtain ⟨eq, scalar, pos⟩ := localScalarArray_iff.mp he
        simp only [Bool.false_eq_true, ite_false]
        rcases hs : m.reserveLocalArray x.id t n with f | ⟨mid, a⟩
        · exact .arrayError hr eq scalar pos hs
        · exact .array hr eq scalar pos hs

theorem scalarTail_iff : ScalarTail i a n v k vs m s ↔ finishTail i a n v k vs m = s := by
  constructor
  · intro h
    cases h with
    | done h | error h => simp [finishTail, h]
  · rintro rfl
    unfold finishTail
    cases h : m.fillScalarTail a n v with
    | ok => exact .done h
    | error => exact .error h

end Theseus
