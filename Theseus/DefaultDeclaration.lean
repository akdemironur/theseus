import Theseus.Control

namespace Theseus

theorem localScalarArray_iff :
    localScalarArray ty = some (t, n) ↔
    ty = .array t n ∧ Memory.scalarElement t = true ∧ 0 < n := by
  cases ty <;> simp [localScalarArray]
  grind

/-- [basic.scope.pdecl]/1, [dcl.init]/7.2–3. A declaration without an
    initializer reserves a named slot before starting any lifetime. An
    array starts with an empty prefix. No element expression is evaluated. -/
inductive DefaultDeclaration (i : Info) (x : Param) (k : Code) (vs : Stack) (m : Memory) :
    State → Prop where
  | scalar : x.isRef = false → Memory.scalarElement x.ty = true →
      m.reserveLocal x = .ok (mid, a) →
      DefaultDeclaration i x k vs m (.live (.initLocal i x a :: k) (.uninit :: vs) mid)
  | scalarError : x.isRef = false → Memory.scalarElement x.ty = true →
      m.reserveLocal x = .error f → DefaultDeclaration i x k vs m (checked i (.error f))
  | array : x.isRef = false → x.ty = .array t n → Memory.scalarElement t = true → 0 < n →
      m.reserveLocalArray x.id t n = .ok (mid, a) →
      DefaultDeclaration i x k vs m (.live (.defaultArray i a :: k) vs mid)
  | arrayError : x.isRef = false → x.ty = .array t n → Memory.scalarElement t = true → 0 < n →
      m.reserveLocalArray x.id t n = .error f →
      DefaultDeclaration i x k vs m (checked i (.error f))
  | reference : x.isRef = true → DefaultDeclaration i x k vs m
      (checked i (.error (.unsupported "missing reference initializer")))
  | invalid : x.isRef = false → Memory.scalarElement x.ty = false →
      (∀ t n, x.ty = .array t n → Memory.scalarElement t = true → 0 < n → False) →
      DefaultDeclaration i x k vs m (checked i (.error (.unsupported "expected scalar storage")))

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

/-- Empty list-initialization supplies the element's zero. In contrast,
    an omitted initializer completes with indeterminate cells. Both
    completions respect the prefix already stored. -/
inductive ScalarTail (i : Info) (a : Addr) (start : Nat) (v : Value)
    (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | done : m.fillScalarTail a start v = .ok out → ScalarTail i a start v k vs m (.live k vs out)
  | error : m.fillScalarTail a start v = .error f → ScalarTail i a start v k vs m (checked i (.error f))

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
