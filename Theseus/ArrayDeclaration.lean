import Theseus.Control

namespace Theseus

/-- Each initializer supplies exactly one value, to its own cell. The
    final suffix fill must be sequenced after every explicit store. -/
inductive ScalarItems (i : Info) (a : Addr) (t : Ty) : Nat → List Expr → Code → Code → Prop where
  | done : ScalarItems i a t n [] k (.fillTail i a n t :: k)
  | next {x : Expr} : ScalarItems i a t (n+1) xs k code →
      ScalarItems i a t n (x :: xs) k
        (.eval x :: .storeItem x.info {a with index := n} :: code)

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

/-- Read the full instruction sequence directly from the indexed source
    clauses. The suffix begins at the first index outside that prefix. -/
theorem ScalarItems.ordered (h : ScalarItems i a t n xs k code) :
    code = (xs.zipIdx n).flatMap (fun (x, j) =>
        [Instr.eval x, .storeItem x.info {a with index := j}]) ++
      .fillTail i a (n + xs.length) t :: k := by
  induction h with
  | done => rfl
  | next _ ih =>
    rw [ih, List.zipIdx_cons, List.flatMap_cons, List.length_cons,
      ← Nat.add_assoc, Nat.add_right_comm _ 1]
    rfl

/-- [dcl.init.aggr]/6. A completed clause supplies exactly one operand.
    Propagation from the clause itself never reaches this instruction.
    Store failures are reported at the clause location. -/
inductive ScalarStore (i : Info) (a : Addr) (k : Code) (m : Memory) : Stack → State → Prop where
  | done : m.initItem a v = .ok out → ScalarStore i a k m (v :: vs) (.live k vs out)
  | error : m.initItem a v = .error f → ScalarStore i a k m (v :: vs) (checked i (.error f))
  | empty : ScalarStore i a k m [] (checked i (.error (.unsupported "empty operand stack")))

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

/-- After reservation, record construction and row setup share
    the same complete array identity. Default scalar rows are distinct
    from a list with an implicit value-initialized tail. -/
inductive ArrayRoute (loc i : Info) (t : Ty) (n : Nat) (a : Addr)
    (k : Code) (vs : Stack) (m : Memory) : List Expr → Option Expr → State → Prop where
  | records : arrayType t = false → ArrayRoute loc i t n a k vs m xs fill
      (.live (.arrayNext i (.loc a) n xs fill :: k) vs m)
  | vacuous : arrayType t = true → (∀ name, t.arrayShape.1 ≠ .record name) →
      ArrayRoute loc i t n a k vs m [] none (.live (.startRows i a n none :: k) vs m)
  | missing : arrayType t = true → t.arrayShape.1 = .record name →
      ArrayRoute loc i t n a k vs m [] none
        (checked loc (.error (.unsupported "missing class initializer")))
  | rows : arrayType t = true → (xs ≠ [] ∨ fill ≠ none) → m.beginArray a (.array t n) = .ok m' →
      ArrayRoute loc i t n a k vs m xs fill
        (.live (.startRows i a n (some (xs, fill)) :: k) vs m')
  | failure : arrayType t = true → (xs ≠ [] ∨ fill ≠ none) → m.beginArray a (.array t n) = .error f →
      ArrayRoute loc i t n a k vs m xs fill (checked loc (.error f))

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

/-- N4861 [expr.new]/9. A valid zero bound still requires allocation.
    Even when a filler is present no subobject is initialized. For a
    nonempty array use the same element rules as a declaration. -/
inductive CompositeStart (i : Info) (xs : List Expr) (fill : Option Expr) (k : Code) :
    Checked (Memory × Addr × Ty × Nat × Stack) → State → Prop where
  | error : CompositeStart i xs fill k (.error f) (checked i (.error f))
  | empty : CompositeStart i xs fill k (.ok (m, a, t, 0, vs))
      (.live (.arrayNext i (.loc a) 0 [] none :: k) vs m)
  | nonempty : ArrayRoute i i t (n+1) a k vs m xs fill out →
      CompositeStart i xs fill k (.ok (m, a, t, n+1, vs)) out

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

/-- N4861 [dcl.init]/17.5 and [dcl.init.aggr]. Bounds are checked before
    reservation. Neither a failed reservation nor excess clauses schedule
    any element evaluation. Both initialization forms use the same loops. -/
inductive ArrayPreparation (p : Program) (x : Param) (loc : Info) (t : Ty) (n : Nat)
    (k : Code) (vs : Stack) (m : Memory) : Expr → State → Prop where
  | scalar : xs.length ≤ n → scalarReservation m x = .ok (m', a) →
      ScalarItems i a t 0 xs (.push (.loc a) :: k) code →
      ArrayPreparation p x loc t n k vs m (.initList i xs) (.live code vs m')
  | scalarError : xs.length ≤ n → scalarReservation m x = .error f →
      ArrayPreparation p x loc t n k vs m (.initList i xs) (checked loc (.error f))
  | aggregate : xs.length ≤ n → aggregateReservation p m x t n = .ok (m', a) →
      ArrayRoute loc i t n a k vs m' xs fill out →
      ArrayPreparation p x loc t n k vs m (.recordArray i xs fill) out
  | aggregateError : xs.length ≤ n → aggregateReservation p m x t n = .error f →
      ArrayPreparation p x loc t n k vs m (.recordArray i xs fill) (checked loc (.error f))
  | excess : xs.length > n → (e = .initList i xs ∨ ∃ fill, e = .recordArray i xs fill) →
      ArrayPreparation p x loc t n k vs m e
        (checked loc (.error (.unsupported "excess local array initializers")))
  | invalid : (∀ i xs, e ≠ .initList i xs) → (∀ i xs fill, e ≠ .recordArray i xs fill) →
      ArrayPreparation p x loc t n k vs m e
        (checked loc (.error (.unsupported "expected local array initializers")))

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

/-- The declaration and initializer must agree on the complete array type. -/
inductive LocalArray (p : Program) (x : Param) (loc : Info) (init : Expr)
    (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | ready : x.ty = .array t n → x.isRef = false → 0 < n → (init.info.ty == x.ty) = true →
      ArrayPreparation p x loc t n k vs m init out → LocalArray p x loc init k vs m out
  | mismatch : x.ty = .array t n →
      ¬(x.isRef = false ∧ 0 < n ∧ (init.info.ty == x.ty) = true) →
      LocalArray p x loc init k vs m
        (checked loc (.error (.unsupported "invalid local array initializer")))
  | invalid : (∀ t n, x.ty ≠ .array t n) → LocalArray p x loc init k vs m
      (checked loc (.error (.unsupported "expected array declaration")))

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

/-- The initializer's temporary scope is committed only after the array
    finishes. Its final value is then bound in the enclosing scope. -/
inductive ArrayDeclaration (p : Program) (x : Param) :
    Expr → Code → Stack → Memory → State → Prop where
  | direct {e : Expr} : (∀ i init, e ≠ .cleanup i init) →
      LocalArray p x e.info e (.drop :: k) vs m out → ArrayDeclaration p x e k vs m out
  | cleanup {m : Memory} : LocalArray p x i init
      (.promote i :: .bindOuter i {x with isRef := true} :: .leave :: k) vs m.enter out →
      ArrayDeclaration p x (.cleanup i init) k vs m out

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

private theorem startChildren_scopes {t : Ty}
    (child : ∀ {m out : Memory} {a : Addr}, m.beginArray a t = .ok out → out.scopes = m.scopes)
    {m out : Memory} {xs : List Addr}
    (h : xs.foldlM (fun mem a => mem.beginArray a t) m = .ok out) : out.scopes = m.scopes := by
  induction xs generalizing m with
  | nil => cases h; rfl
  | cons a xs ih =>
    rw [List.foldlM_cons] at h
    cases he : m.beginArray a t <;> simp only [he, Bind.bind, Except.bind] at h
    · contradiction
    · exact (ih h).trans (child he)

/-- Marking all scalar rows as pending cannot alter the current binding
    or ownership, even if the row tree already exists. -/
theorem Memory.beginArray_scopes {m out : Memory} {a : Addr} {t : Ty}
    (h : m.beginArray a t = .ok out) : out.scopes = m.scopes := by
  induction t generalizing m out a with
  | array t n ih =>
    rw [Memory.beginArray] at h
    simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h; rfl
    · split at h
      · contradiction
      · split at h <;> try contradiction
        rw [← Array.foldlM_toList] at h
        have same := startChildren_scopes (t := t) (fun hh => ih hh) h
        exact same
  | _ => cases h

theorem scalarReservation_lookup {m out : Memory}
    (h : scalarReservation m x = .ok (out, a)) : out.lookup x.id = .ok (.loc a) := by
  unfold scalarReservation at h
  split at h
  · exact Memory.reserveLocalArray_lookup h
  · contradiction

theorem aggregateReservation_lookup {m out : Memory}
    (h : aggregateReservation p m x t n = .ok (out, a)) : out.lookup x.id = .ok (.loc a) := by
  unfold aggregateReservation at h
  rcases hr : m.reserveArray t n false p.records with f | ⟨reserved, v⟩ <;>
    simp only [hr, Bind.bind, Except.bind] at h
  · contradiction
  cases v <;> try contradiction
  rename_i addr
  cases hb : reserved.bind x.id true (.loc addr) <;> simp only [hb] at h
  · contradiction
  cases h
  exact (Memory.reference_alias hb).1

/-- Before any element runs, a successful declaration has already
    installed the lexical name for its array. -/
private theorem ArrayPreparation.bound
    (h : ArrayPreparation p x loc t n k vs m e result)
    (live : result = .live code stack out) :
    ∃ a, out.lookup x.id = .ok (.loc a) := by
  cases h with
  | scalar fit hr items =>
    cases live
    exact ⟨_, scalarReservation_lookup hr⟩
  | aggregate fit hr route =>
    have bound := aggregateReservation_lookup hr
    cases route with
    | records | vacuous =>
      cases live
      exact ⟨_, bound⟩
    | rows ht supplied hb =>
      cases live
      exact ⟨_, by simp only [Memory.lookup, Memory.beginArray_scopes hb]; exact bound⟩
    | @failure _ _ f => cases f <;> contradiction
    | missing => contradiction
  | @scalarError f | @aggregateError f =>
    cases f <;> contradiction
  | excess | invalid => contradiction

theorem ArrayDeclaration.bound (h : ArrayDeclaration p x e k vs m result)
    (live : result = .live code stack out) :
    ∃ a, out.lookup x.id = .ok (.loc a) := by
  cases h with
  | direct _ plan | cleanup plan =>
    cases plan with
    | ready _ _ _ _ prepared => exact prepared.bound live
    | mismatch | invalid => contradiction

end Theseus
