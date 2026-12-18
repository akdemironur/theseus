import Theseus.ArrayDeclaration

namespace Theseus

/-- Only the outer prefix counts against the runtime bound. A row
    initializer supplies one element, regardless of its inner extent. -/
inductive ArrayRequest where
  | uninitialized (ty : Ty)
  | scalars (ty : Ty) (xs : List Expr)
  | composite (i : Info) (xs : List Expr) (fill : Option Expr)

def ArrayRequest.count : ArrayRequest → Nat
  | .uninitialized _ => 0
  | .scalars _ xs | .composite _ xs _ => xs.length

/-- Classify the typed initializer without evaluating it. The extent in
    Clang's array type can describe only the explicitly supplied prefix. -/
def arrayRequest (i : Info) (init : Option Expr) : Checked ArrayRequest := do
  let .ptr t := i.ty | throw (.unsupported "new[] must return a pointer")
  let composite := match t with | .array .. | .record _ => true | _ => false
  match init with
  | none =>
    if let .array .. := t then return .composite {i with ty := .array t 0} [] none
    if composite || t == .void then throw (.unsupported "missing element initialization")
    return .uninitialized t
  | some e =>
    let .array item _ := e.info.ty | throw (.unsupported "expected array initializer")
    unless item == t do throw (.unsupported "array element type mismatch")
    match e, composite with
    | .initList _ xs, false => return .scalars t xs
    | .recordArray ai xs fill, true => return .composite ai xs fill
    | _, _ => throw (.unsupported "array initializer shape mismatch")

/-- N4861 [expr.new]/9.6.2. The ordinary throwing allocation form raises
    a fresh exception without evaluating a single initializer. No handler
    in this subset can inspect its implementation-defined representation. -/
inductive LengthFailure (i : Info) (k : Code) (vs : Stack) (m : Memory) : State → Prop where
  | constant : m.inConstant = true →
      LengthFailure i k vs m (checked i (.error (.unsupported "throw in constant evaluation")))
  | raise : m.inConstant = false → m.newLengthException = .ok (out, obj) →
      LengthFailure i k vs m (.live (.propagate ⟨lengthExceptionTy, obj⟩ :: k) vs out)
  | error : m.inConstant = false → m.newLengthException = .error f →
      LengthFailure i k vs m (checked i (.error f))

def badLength (i : Info) (k : Code) (vs : Stack) (m : Memory) : State :=
  if m.inConstant then checked i (.error (.unsupported "throw in constant evaluation"))
  else match m.newLengthException with
    | .ok (out, obj) => .live (.propagate ⟨lengthExceptionTy, obj⟩ :: k) vs out
    | .error f => checked i (.error f)

theorem lengthFailure_iff : LengthFailure i k vs m t ↔ badLength i k vs m = t := by
  constructor
  · intro h
    cases h with
    | constant h => simp [badLength, h]
    | raise h ex | error h ex => simp [badLength, h, ex]
  · rintro rfl
    cases h : m.inConstant
    · simp only [badLength, h, Bool.false_eq_true, ite_false]
      rcases he : m.newLengthException with f | ⟨out, obj⟩
      · exact .error h he
      · exact .raise h he
    · simp only [badLength, h, ite_true]; exact .constant h

/-- [expr.new]/22–25. A vacuously initialized array can be returned
    immediately. Otherwise the pointer is unavailable until the explicit
    prefix and implicit suffix have both finished. -/
inductive BeginAllocation (i : Info) (n : Nat) (k : Code) (vs : Stack) (m : Memory) :
    ArrayRequest → State → Prop where
  | uninitialized : m.alloc true n [] .uninit (some ty) = .ok (out, ptr) →
      BeginAllocation i n k vs m (.uninitialized ty) (.live k (ptr :: vs) out)
  | uninitializedError : m.alloc true n [] .uninit (some ty) = .error f →
      BeginAllocation i n k vs m (.uninitialized ty) (checked i (.error f))
  | scalars : m.reserveScalarArray ty n = .ok (out, a) →
      ScalarItems i a ty 0 xs (.publishArray i a :: k) code →
      BeginAllocation i n k vs m (.scalars ty xs) (.live code vs out)
  | scalarError : m.reserveScalarArray ty n = .error f →
      BeginAllocation i n k vs m (.scalars ty xs) (checked i (.error f))
  | composite : BeginAllocation i n k vs m (.composite ai xs fill)
      (.live (.startArray ai true xs fill :: k) (.num n :: vs) m)

def beginAllocation (i : Info) (n : Nat) (k : Code) (vs : Stack) (m : Memory) : ArrayRequest → State
  | .uninitialized ty =>
    match m.alloc true n [] .uninit (some ty) with
    | .ok (out, ptr) => .live k (ptr :: vs) out
    | .error f => checked i (.error f)
  | .scalars ty xs =>
    match m.reserveScalarArray ty n with
    | .ok (out, a) => .live (scalarItems i a ty 0 xs (.publishArray i a :: k)) vs out
    | .error f => checked i (.error f)
  | .composite ai xs fill => .live (.startArray ai true xs fill :: k) (.num n :: vs) m

theorem beginAllocation_iff :
    BeginAllocation i n k vs m req t ↔ beginAllocation i n k vs m req = t := by
  constructor
  · intro h
    cases h with
    | uninitialized h | uninitializedError h | scalarError h => simp [beginAllocation, h]
    | scalars h plan => simp [beginAllocation, h, scalarItems_iff.mp plan]
    | composite => rfl
  · rintro rfl
    cases req with
    | uninitialized ty =>
      simp only [beginAllocation]
      rcases h : m.alloc true n [] .uninit (some ty) with f | ⟨out, ptr⟩
      · exact .uninitializedError h
      · exact .uninitialized h
    | scalars ty xs =>
      simp only [beginAllocation]
      rcases h : m.reserveScalarArray ty n with f | ⟨out, a⟩
      · exact .scalarError h
      · exact .scalars h (scalarItems_iff.mpr rfl)
    | composite => exact .composite

/-- The sign test in [expr.new]/9.1 is on the operand before conversion
    to size_t. For /9.4 the prefix count includes either syntax (CWG 3011). -/
inductive ArrayBound (i : Info) (k : Code) (m : Memory) :
    Checked ArrayRequest → Stack → State → Prop where
  | malformed : ArrayBound i k m (.error f) vs (checked i (.error f))
  | empty : ArrayBound i k m (.ok req) [] (checked i (.error (.unsupported "missing array bound")))
  | noninteger : (∀ n, v ≠ .num n) → ArrayBound i k m (.ok req) (v :: vs)
      (checked i (.error (.unsupported "expected an integer array bound")))
  | negative : n < 0 → LengthFailure i k vs m t →
      ArrayBound i k m (.ok req) (.num n :: vs) t
  | excess {req : ArrayRequest} : 0 ≤ n → n.toNat < req.count → LengthFailure i k vs m t →
      ArrayBound i k m (.ok req) (.num n :: vs) t
  | valid {req : ArrayRequest} : 0 ≤ n → req.count ≤ n.toNat →
      BeginAllocation i n.toNat k vs m req t → ArrayBound i k m (.ok req) (.num n :: vs) t

def allocateArray (i : Info) (k : Code) (m : Memory) : Checked ArrayRequest → Stack → State
  | .error f, _ => checked i (.error f)
  | .ok _, [] => checked i (.error (.unsupported "missing array bound"))
  | .ok req, .num n :: vs =>
    if n < req.count then badLength i k vs m else beginAllocation i n.toNat k vs m req
  | .ok _, _ :: _ => checked i (.error (.unsupported "expected an integer array bound"))

theorem arrayBound_iff : ArrayBound i k m request vs t ↔ allocateArray i k m request vs = t := by
  constructor
  · intro h
    cases h with
    | malformed | empty => rfl
    | @noninteger v _ _ no => cases v <;> first | rfl | exact (no _ rfl).elim
    | @negative n _ _ req lt fail =>
      rw [allocateArray, ite_eq_left (show n < (req.count : Int) by omega)]
      exact lengthFailure_iff.mp fail
    | @excess n _ _ req hn lt fail =>
      rw [allocateArray, ite_eq_left (show n < (req.count : Int) by omega)]
      exact lengthFailure_iff.mp fail
    | @valid n _ _ req hn fit start =>
      rw [allocateArray, ite_eq_right (show ¬n < (req.count : Int) by omega)]
      exact beginAllocation_iff.mp start
  · rintro rfl
    cases request with
    | error => exact .malformed
    | ok req =>
      cases vs with
      | nil => exact .empty
      | cons v vs =>
        cases v
        case num n =>
          rw [allocateArray]
          split
          · by_cases h : n < 0
            · exact .negative h (lengthFailure_iff.mpr rfl)
            · exact .excess (by omega) (by omega) (lengthFailure_iff.mpr rfl)
          · exact .valid (by omega) (by omega) (beginAllocation_iff.mpr rfl)
        all_goals exact .noninteger (by simp)

/-- No derivation for an insufficient bound can reach an allocation
    rule. This also covers negative bounds with an empty prefix. -/
theorem ArrayBound.short {req : ArrayRequest}
    (h : ArrayBound i k m (.ok req) (.num n :: vs) t)
    (short : n < (req.count : Int)) : LengthFailure i k vs m t := by
  cases h with
  | noninteger no => exact (no _ rfl).elim
  | negative _ fail | excess _ _ fail => exact fail
  | valid _ _ _ => omega

/-- Even the continuation, the operand stack and any pending outer
    cleanup are independent of the skipped initializer expressions. -/
theorem short_array_throws {req : ArrayRequest} (short : n < (req.count : Int))
    (ordinary : m.inConstant = false) (fresh : m.newLengthException = .ok (out, obj)) :
    allocateArray i k m (.ok req) (.num n :: vs) =
      .live (.propagate ⟨lengthExceptionTy, obj⟩ :: k) vs out := by
  simp [allocateArray, short, badLength, ordinary, fresh]

inductive PublishArray (i : Info) (a : Addr) (k : Code) (vs : Stack) (m : Memory) :
    State → Prop where
  | success : m.releaseScalarArray a = .ok out → PublishArray i a k vs m (.live k (.ptr a :: vs) out)
  | failure : m.releaseScalarArray a = .error f → PublishArray i a k vs m (checked i (.error f))

def publishArray (i : Info) (a : Addr) (k : Code) (vs : Stack) (m : Memory) : State :=
  match m.releaseScalarArray a with
  | .ok out => .live k (.ptr a :: vs) out
  | .error f => checked i (.error f)

theorem publishArray_iff : PublishArray i a k vs m t ↔ publishArray i a k vs m = t := by
  constructor
  · intro h
    cases h with
    | success h | failure h => simp [publishArray, h]
  · rintro rfl
    unfold publishArray
    cases h : m.releaseScalarArray a with
    | ok => exact .success h
    | error => exact .failure h

end Theseus
