import Theseus.Initialization
import Theseus.ControlSteps

namespace Theseus

theorem scalarItems_iff :
    ScalarItems i a t n xs k code ↔ scalarItems i a t n xs k = code := by
  constructor
  · intro h
    induction h with
    | done => rfl
    | next _ ih => rw [scalarItems, ih]
  · rintro rfl
    induction xs generalizing n with
    | nil => exact .done
    | cons _ _ ih => exact .next ih

theorem scalarStore_iff : ScalarStore i a k m vs t ↔ storeItem i a k vs m = t := by
  constructor
  · intro h
    cases h with
    | done h => simp [storeItem, pop, h, Bind.bind, Except.bind]; rfl
    | error h => simp [storeItem, pop, h, Bind.bind, Except.bind]
    | empty => rfl
  · rintro rfl
    cases vs with
    | nil => exact .empty
    | cons v vs =>
      simp only [storeItem, pop, Bind.bind, Except.bind]
      cases h : m.initItem a v with
      | ok => exact .done h
      | error => exact .error h

private theorem supplied_iff {xs : List Expr} {fill : Option Expr} :
    (xs.isEmpty && fill.isNone) = false ↔ xs ≠ [] ∨ fill ≠ none := by
  cases xs <;> cases fill <;> simp

theorem arrayRoute_iff : ArrayRoute loc i t n a k vs m xs fill out ↔
    routeArray loc i t n a xs fill k vs m = out := by
  constructor
  · intro h
    cases h with
    | records ht => simp [routeArray, ht]
    | vacuous ht scalar =>
      simp only [routeArray, ht, ite_true]
      cases h : t.arrayShape.1 <;> first | rfl | exact (scalar _ h).elim
    | missing ht record => simp [routeArray, ht, record]
    | rows ht supplied hb | failure ht supplied hb =>
      simp only [routeArray, ht, ite_true, supplied_iff.mpr supplied, Bool.false_eq_true, ite_false, hb]
  · rintro rfl
    cases ht : arrayType t <;> simp only [routeArray, ht, Bool.false_eq_true, ite_false, ite_true]
    · exact .records ht
    cases hs : xs.isEmpty && fill.isNone
    · cases hb : m.beginArray a (.array t n) with
      | error => exact .failure ht (supplied_iff.mp hs) hb
      | ok => exact .rows ht (supplied_iff.mp hs) hb
    · simp at hs
      obtain ⟨rfl, rfl⟩ := hs
      cases he : t.arrayShape.1 <;> first | exact .missing ht he | exact .vacuous ht (by simp [he])

theorem compositeStart_iff : CompositeStart i xs fill k r out ↔
    startArray i xs fill k r = out := by
  constructor
  · intro h
    cases h with
    | error | empty => rfl
    | nonempty h => exact arrayRoute_iff.mp h
  · rintro rfl
    rcases r with f | ⟨m, a, t, _ | n, vs⟩
    · exact .error
    · exact .empty
    · exact .nonempty (arrayRoute_iff.mpr rfl)

theorem arrayPreparation_iff : ArrayPreparation p x loc t n k vs m e out ↔
    prepareArray p x loc t n k vs m e = out := by
  constructor
  · intro h
    cases h with
    | scalar fit hr items => simp [prepareArray, Nat.not_lt.mpr fit, hr, scalarItems_iff.mp items]
    | aggregate fit hr route => simp [prepareArray, Nat.not_lt.mpr fit, hr, arrayRoute_iff.mp route]
    | scalarError fit hr | aggregateError fit hr => simp [prepareArray, Nat.not_lt.mpr fit, hr]
    | excess h eq => rcases eq with rfl | ⟨_, rfl⟩ <;> simp [prepareArray, h]
    | invalid h₁ h₂ =>
      cases e <;> first | rfl | exact (h₁ _ _ rfl).elim | exact (h₂ _ _ _ rfl).elim
  · rintro rfl
    cases e
    case initList i xs =>
      by_cases h : xs.length > n
      · rw [prepareArray, ite_eq_left h]
        exact .excess h (.inl rfl)
      rw [prepareArray, ite_eq_right h]
      rcases hr : scalarReservation m x with f | ⟨m', a⟩
      · exact .scalarError (Nat.le_of_not_gt h) hr
      · exact .scalar (Nat.le_of_not_gt h) hr (scalarItems_iff.mpr rfl)
    case recordArray i xs fill =>
      by_cases h : xs.length > n
      · rw [prepareArray, ite_eq_left h]
        exact .excess h (.inr ⟨_, rfl⟩)
      rw [prepareArray, ite_eq_right h]
      rcases hr : aggregateReservation p m x t n with f | ⟨m', a⟩
      · exact .aggregateError (Nat.le_of_not_gt h) hr
      · exact .aggregate (Nat.le_of_not_gt h) hr (arrayRoute_iff.mpr rfl)
    all_goals exact .invalid (by simp) (by simp)

theorem localArray_iff : LocalArray p x loc init k vs m out ↔
    localArray p x loc init k vs m = out := by
  constructor
  · intro h
    cases h with
    | ready ht href hn he hp =>
      simp only [localArray, ht, href, Bool.not_false, decide_eq_true hn, Bool.true_and,
        ht ▸ he, ite_true, arrayPreparation_iff.mp hp]
    | mismatch ht bad =>
      simp only [localArray, ht]
      split
      · rename_i h
        exact (bad (by simpa [ht, and_assoc] using h)).elim
      · rfl
    | invalid no =>
      cases ht : x.ty <;> first | exact (no _ _ ht).elim | simp [localArray, ht]
  · rintro rfl
    cases ht : x.ty
    case array t n =>
      simp only [localArray, ht]
      split
      · rename_i h
        have valid : x.isRef = false ∧ 0 < n ∧ (init.info.ty == x.ty) = true := by
          simpa [ht, and_assoc] using h
        exact .ready ht valid.1 valid.2.1 valid.2.2 (arrayPreparation_iff.mpr rfl)
      · rename_i h
        exact .mismatch ht (by simpa [ht, and_assoc] using h)
    all_goals
      simp only [localArray, ht]
      exact .invalid (by simp [ht])

theorem arrayDeclaration_iff :
    ArrayDeclaration p x e k vs m t ↔ declareArray p x e k vs m = t := by
  constructor
  · intro h
    cases h with
    | direct no h =>
      cases e <;> first | exact localArray_iff.mp h | exact (no _ _ rfl).elim
    | cleanup h => exact localArray_iff.mp h
  · rintro rfl
    cases e <;> first
      | exact .cleanup (localArray_iff.mpr rfl)
      | exact .direct (by simp) (localArray_iff.mpr rfl)

end Theseus
