import Theseus.ArrayDeclaration

namespace Theseus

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
